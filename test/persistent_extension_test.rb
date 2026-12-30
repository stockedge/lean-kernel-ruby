# frozen_string_literal: true

require "minitest/autorun"
require_relative "../tools/olean"
require_relative "../tools/persistent_extension_state_probe"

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

  def test_custom_import_callback_can_inspect_the_importing_environment
    seen = []
    ext = MiniLean::CustomPersistentExtension.new("ContextualImport",
      initial: [],
      add_imported: ->(modules, env) {
        seen << [modules, env.module_names]
        modules.flatten
      },
      add_entry: ->(state, value) { state + [value] },
      export_entries: ->(_env, state) { { exported: state, server: state, private: state } })
    base = MiniLean::Checker.new(module_names: ["Parent"], extensions: [ext])

    env = ext.restore(base, { "Parent" => [["ContextualImport", "exported", 7]] })

    assert_equal [[7]], seen.fetch(0).first
    assert_equal ["Parent"], seen.fetch(0).last
    assert_equal [7], ext.get_state(env)
  end

  def test_custom_import_callback_preserves_legacy_and_optional_argument_forms
    calls = []
    legacy = MiniLean::CustomPersistentExtension.new("LegacyImport",
      initial: [], add_imported: ->(modules) { modules.flatten },
      add_entry: ->(state, value) { state + [value] },
      export_entries: ->(_env, state) { { exported: state, server: state, private: state } })
    optional = MiniLean::CustomPersistentExtension.new("OptionalImport",
      initial: [], add_imported: ->(modules = [], env = nil) {
        calls << [modules, env.module_names]
        modules.flatten
      },
      add_entry: ->(state, value) { state + [value] },
      export_entries: ->(_env, state) { { exported: state, server: state, private: state } })
    base = MiniLean::Checker.new(module_names: ["Parent"], extensions: [legacy, optional])

    restored = legacy.restore(base, { "Parent" => [["LegacyImport", "exported", 3]] })
    optional_restored = optional.restore(restored, { "Parent" => [["OptionalImport", "exported", 4]] })

    assert_equal [3], legacy.get_state(optional_restored)
    assert_equal [4], optional.get_state(optional_restored)
    assert_equal [[[[4]], base.module_names]], calls
  end

  def test_existing_add_imported_override_without_environment_argument_still_works
    ext_class = Class.new(MiniLean::PersistentEnvExtension) do
      private

      def initial_state = []
      def add_imported(modules) = modules.flatten
    end
    ext = ext_class.new("OverriddenImport")

    env = ext.restore(@base, { "Parent" => [["OverriddenImport", "exported", 9]] })

    assert_equal [9], ext.get_state(env)
  end

  def test_single_optional_callback_argument_stays_legacy_compatible
    received = []
    ext = MiniLean::CustomPersistentExtension.new("SingleOptionalImport",
      initial: [], add_imported: ->(modules = []) { received << modules; modules.flatten },
      add_entry: ->(state, value) { state + [value] },
      export_entries: ->(_env, state) { { exported: state, server: state, private: state } })

    env = ext.restore(@base, { "Parent" => [["SingleOptionalImport", "exported", 6]] })

    assert_equal [[[6]]], received
    assert_equal [6], ext.get_state(env)
  end

  def test_add_imported_override_can_require_environment_keyword
    seen_modules = []
    ext_class = Class.new(MiniLean::PersistentEnvExtension) do
      private

      def initial_state = []
    end
    ext_class.define_method(:add_imported) do |modules, env:|
      seen_modules << env.module_names
      modules.flatten
    end
    ext_class.send(:private, :add_imported)
    ext = ext_class.new("RequiredEnvKeyword")
    base = MiniLean::Checker.new(module_names: ["Parent"], extensions: [ext])

    env = ext.restore(base, { "Parent" => [["RequiredEnvKeyword", "exported", 11]] })

    assert_equal [["Parent"]], seen_modules
    assert_equal [11], ext.get_state(env)
  end

  def test_import_callback_callable_object_receives_environment_when_supported
    callback = Class.new do
      attr_reader :environment

      def call(modules, env = nil)
        @environment = env
        modules.flatten
      end
    end.new
    ext = MiniLean::CustomPersistentExtension.new("CallableImport",
      initial: [], add_imported: callback,
      add_entry: ->(state, value) { state + [value] },
      export_entries: ->(_env, state) { { exported: state, server: state, private: state } })
    base = MiniLean::Checker.new(module_names: ["Parent"], extensions: [ext])

    env = ext.restore(base, { "Parent" => [["CallableImport", "exported", 5]] })

    assert_same base, callback.environment
    assert_equal [5], ext.get_state(env)
  end

  def test_import_callback_receives_frozen_options_with_environment
    observed = []
    callback = ->(modules, env, options) { observed << [modules, env.module_names, options]; [] }
    ext = MiniLean::CustomPersistentExtension.new("OptionsImport",
      initial: [], add_imported: callback,
      add_entry: ->(state, value) { state + [value] },
      export_entries: ->(_env, state) { { exported: state, server: state, private: state } })
    base = MiniLean::Checker.new(module_names: ["Parent"], extensions: [ext])
    options = { "trace.OptionsImport" => true, "maxRecDepth" => 123 }

    env = ext.restore(base, { "Parent" => [["OptionsImport", "exported", 1]] }, options: options)

    assert_equal [[[1]], ["Parent"], options], observed.fetch(0)
    assert observed.fetch(0).last.frozen?
    assert_raises(FrozenError) { observed.fetch(0).last["maxRecDepth"] = 456 }
    assert_equal [], ext.get_state(env)
  end

  def test_olean_import_passes_typed_options_to_extension_callbacks
    name = "Registered.OptionsImport"
    observed = []
    options = { "trace.OptionsImport" => true, "maxRecDepth" => 123,
                "importExample.delta" => "enabled", "importExample.offset" => ["int", 8],
                "importExample.alias" => ["name", "Import.Example"],
                "importExample.numericAlias" => ["name", ["Import", 2]] }
    MiniLean::Olean.register_extension(name) do
      MiniLean::CustomPersistentExtension.new(name,
        initial: [], add_imported: ->(modules, env, received_options) {
          observed << [modules, env.module_names, received_options]
          []
        },
        add_entry: ->(state, value) { state + [value] },
        export_entries: ->(_env, state) { { exported: state, server: state, private: state } })
    end

    env = MiniLean::Olean.import_modules(["Init.Prelude"], options: options)

    assert_includes env.module_names, "Init.Prelude"
    assert_equal env.module_names.length, observed.fetch(0).first.length
    assert observed.fetch(0).first.all?(&:empty?)
    assert_equal env.module_names, observed.fetch(0)[1]
    assert_equal options, observed.fetch(0)[2]
    assert observed.fetch(0)[2].frozen?
  ensure
    MiniLean::Olean.unregister_extension(name) if name
  end

  def test_all_lean_option_data_values_round_trip_including_syntax
    substring = { "str" => "  ident  ", "startPos" => { "byteIdx" => 2 },
                  "stopPos" => { "byteIdx" => 7 } }
    syntax = { "node" => {
      "info" => { "synthetic" => { "pos" => { "byteIdx" => 1 },
                                    "endPos" => { "byteIdx" => 8 }, "canonical" => true } },
      "kind" => ["Parser", "quoted", 2],
      "args" => [
        "missing",
        { "atom" => { "info" => { "original" => {
          "leading" => { "str" => "  ", "startPos" => { "byteIdx" => 0 }, "stopPos" => { "byteIdx" => 2 } },
          "pos" => { "byteIdx" => 2 }, "trailing" => substring,
          "endPos" => { "byteIdx" => 7 } } }, "val" => ":=" } },
        { "ident" => { "info" => "none", "rawVal" => substring,
          "val" => ["Macro", "generated", 4],
          "preresolved" => [
            { "namespace" => ["Macro", "Scope"] },
            { "decl" => { "name" => ["Macro", "target", 3], "fields" => ["field", "nested"] } }
          ] } }
      ]
    } }
    options = { "test.bool" => true, "test.string" => "text", "test.nat" => 17,
                "test.int" => ["int", 17], "test.name" => ["name", ["Name.With.Dot", 6]],
                "test.syntax" => ["syntax", syntax] }

    expected = JSON.parse(MiniLean::Olean.encode_import_options(options))
    actual = MiniLean::Olean.round_trip_import_options(options)

    assert_equal expected, actual
  end

  def test_registered_extension_initializer_and_import_state_are_used_by_olean_read
    name = "Registered.ExtensionProbe"
    initial_calls = 0
    factory_calls = 0
    imported_modules = []
    writer_ext = MiniLean::CustomPersistentExtension.new(name,
      initial: { total: 0, local: [] },
      add_imported: ->(modules) { { total: modules.flatten.sum, local: [] } },
      add_entry: ->(state, value) { state.merge(local: state.fetch(:local) + [value]) },
      export_entries: lambda do |_env, state|
        values = state.fetch(:local)
        { exported: values, server: values, private: values }
      end)
    writer = MiniLean::Checker.new(extensions: [writer_ext])
    writer = writer_ext.add_entry(writer, 3)
    writer = writer_ext.add_entry(writer, 5)

    MiniLean::Olean.register_extension(name) do
      factory_calls += 1
      MiniLean::CustomPersistentExtension.new(name,
        initial_factory: -> { initial_calls += 1; { total: 0, local: [] } },
        add_imported: lambda do |modules|
          imported_modules << modules
          { total: modules.flatten.sum, local: [] }
        end,
        add_entry: ->(state, value) { state.merge(local: state.fetch(:local) + [value]) },
        export_entries: lambda do |_env, state|
          values = state.fetch(:local)
          { exported: values, server: values, private: values }
        end)
    end

    assert_raises(ArgumentError) { MiniLean::Olean.register_extension(name) { raise "must not run" } }

    Dir.mktmpdir do |dir|
      path = MiniLean::Olean.write(writer, File.join(dir, "RegistryParent.olean"),
                                   module_name: "RegistryParent", exports: {})
      loaded = MiniLean::Olean.read(path, view: :private)
      reader_ext = loaded.persistent_extensions.fetch(0)
      loaded_again = MiniLean::Olean.read(path, view: :private)
      supplied = MiniLean::CustomPersistentExtension.new(name,
        initial: { total: 0, local: [] },
        add_imported: ->(modules) { { total: modules.flatten.sum, local: [] } },
        add_entry: ->(state, value) { state.merge(local: state.fetch(:local) + [value]) },
        export_entries: ->(_env, state) {
          values = state.fetch(:local)
          { exported: values, server: values, private: values }
        })
      explicit = MiniLean::Olean.read(path, view: :private, extensions: [supplied])
      opted_out = MiniLean::Olean.read(path, view: :private, extensions: [])

      assert_equal 2, factory_calls
      assert_equal 2, initial_calls
      assert_equal [[[3, 5]], [[3, 5]]], imported_modules
      assert_equal({ total: 8, local: [] }, reader_ext.get_state(loaded))
      assert_equal({ total: 8, local: [] }, loaded_again.persistent_extensions.fetch(0).get_state(loaded_again))
      refute_same reader_ext, loaded_again.persistent_extensions.fetch(0)
      assert_equal [3, 5], reader_ext.get_module_entries(loaded, "RegistryParent")
      assert_same supplied, explicit.persistent_extensions.fetch(0)
      assert_empty opted_out.persistent_extensions
      assert_equal 2, factory_calls

      changed = reader_ext.add_entry(loaded, 13)
      assert_equal [3, 5], reader_ext.get_module_entries(changed, "RegistryParent")
      assert_equal [3, 5, 13], reader_ext.entries(changed)
      exported = MiniLean::Olean.extension_rows(changed, include_imports: false)
      assert_equal ["Registered.ExtensionProbe", "exported", 13], JSON.parse(exported[:exported].fetch(0))
    end
  ensure
    MiniLean::Olean.unregister_extension(name) if name
  end

  def test_registered_extension_factory_must_return_matching_name
    expected = "Registry.Expected"
    MiniLean::Olean.register_extension(expected) do
      MiniLean::PersistentEnvExtension.new("Registry.Other")
    end

    assert_raises(MiniLean::Error) { MiniLean::Olean.import_modules([]) }
  ensure
    MiniLean::Olean.unregister_extension(expected) if expected
  end

  def test_imported_state_and_export_tables_match_official_lean_fixture
    assert_equal [8, 0, 15, 1, 1, 15, 1, 15, 1, 7],
                 PersistentExtensionStateProbe.compare
  end
end
