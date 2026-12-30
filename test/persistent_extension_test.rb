# frozen_string_literal: true

require "minitest/autorun"
require_relative "../tools/olean"

class PersistentExtensionTest < Minitest::Test
  def setup
    @notes = MiniLean::PersistentEnvExtension.new("Notes")
    @base = MiniLean::Checker.new(extensions: [@notes, MiniLean::EnvExtension.new(0)])
  end

  def test_registration
    other = MiniLean::PersistentEnvExtension.new("Notes")
    assert_raises(ArgumentError) { MiniLean::Checker.new(extensions: [@notes, other]) }
    assert_equal [@notes], @base.persistent_extensions
  end

  def test_branch_and_visibility
    data = { "items" => [nil, false, 1] }
    branch = @notes.add_entry(@base, data, visibility: :server)
    data["items"].clear
    assert_empty @notes.entries(@base)
    assert_equal [{ "items" => [nil, false, 1] }], @notes.entries(branch)
    rows = MiniLean::Olean.extension_rows(branch, include_imports: false)
    assert_equal [0, 1, 1], rows.values.map(&:length)
  end

  def test_invalid_records
    [{ key: 1 }, Float::NAN, Object.new].each do |value|
      assert_raises(ArgumentError) { @notes.add_entry(@base, value) }
    end
    assert_raises(ArgumentError) { @notes.add_entry(@base, nil, visibility: :unknown) }
  end

  def test_state_updates_preserve_imported_entries
    env = @notes.restore(@base, { "Parent" => [["Notes", "private", 7]] })
    changed = @notes.set_state(env, [[:exported, 9]])
    assert_equal [7], @notes.get_module_entries(changed, "Parent")
    assert_equal [7, 9], @notes.entries(changed)
    assert_empty @notes.get_state(env)
  end

  def test_ir_entries_are_restored_separately_and_survive_state_updates
    env = @notes.restore(@base,
      { "Normal" => [["Notes", "private", "ordinary"]], "Empty" => [] },
      ir_modules: {
        "IROnly" => [["Notes", "private", "ir-a"], ["Notes", "private", "ir-b"]],
        "IREmpty" => []
      })

    assert_equal ["ordinary"], @notes.get_module_entries(env, "Normal")
    assert_empty @notes.get_module_entries(env, "IROnly")
    assert_equal ["ir-a", "ir-b"], @notes.get_module_ir_entries(env, "IROnly")
    assert_empty @notes.get_module_ir_entries(env, "IREmpty")
    assert_empty @notes.get_module_ir_entries(env, "Missing")

    changed = @notes.set_state(env, [[:exported, "local"]])
    assert_equal ["ir-a", "ir-b"], @notes.get_module_ir_entries(changed, "IROnly")
    assert_equal ["ordinary", "local"], @notes.entries(changed)
  end

  def test_module_entries_can_select_official_levels_in_one_environment
    env = @notes.restore(@base,
      { "Parent" => [["Notes", "server", "legacy-selected"]] },
      module_entries_by_level: {
        exported: { "Parent" => [["Notes", "exported", "public"]] },
        server: { "Parent" => [["Notes", "server", "server"], ["Notes", "private", "private"]] }
      })

    assert_equal ["public"], @notes.get_module_entries(env, "Parent")
    assert_equal ["legacy-selected"], @notes.get_module_entries(env, "Parent", level: :selected)
    assert_equal ["public"], @notes.get_module_entries(env, "Parent", level: :exported)
    assert_equal ["server", "private"], @notes.get_module_entries(env, "Parent", level: :server)
    assert_equal ["server", "private"], @notes.get_module_entries(env, "Parent", level: :private)
    assert_raises(ArgumentError) { @notes.get_module_entries(env, "Parent", level: :unknown) }

    changed = @notes.set_state(env, [[:exported, "local"]])
    assert_equal ["public"], @notes.get_module_entries(changed, "Parent", level: :exported)
    assert_equal ["server", "private"], @notes.get_module_entries(changed, "Parent", level: :server)
  end

  def test_custom_callbacks_receive_module_boundaries_and_frozen_state
    ext = MiniLean::CustomPersistentExtension.new("Sizes",
      initial: [], track_gen: true,
      add_imported: ->(modules) { modules.map(&:size) },
      add_entry: ->(state, word) { state + [word.length] },
      export_entries: ->(_env, state) { { exported: [], server: [state.sum], private: state } })
    base = MiniLean::Checker.new(extensions: [ext])
    env = ext.restore(base, { "A" => [], "B" => [["Sizes", "private", 42]] })
    branch = ext.add_entry(env, :ruby)
    assert_equal [0, 1], ext.get_state(env)
    assert_equal [0, 1, 4], ext.get_state(branch)
    assert_raises(FrozenError) { ext.get_state(branch).clear }
    assert_equal 1, ext.get_gen(branch)
    rows = MiniLean::Olean.extension_rows(branch, include_imports: true)
    assert_empty rows[:exported]
    assert_equal [["Sizes", "server", 5]], rows[:server].map { |row| JSON.parse(row) }
    assert_equal [42, 0, 1, 4], rows[:private].map { |row| JSON.parse(row).last }
  end
end
