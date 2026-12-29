# frozen_string_literal: true

require "minitest/autorun"
require_relative "../tools/parameter_probe"

class ParameterTest < Minitest::Test
  include MiniLean::Terms

  def test_nested_specialization_needs_visible_parameters_in_every_sibling
    error = "invalid nested inductive datatype, ill-formed declaration"
    expected = %w[plain let beta tail].product(%w[First Second]).map do |shape, name|
      result = %w[plain tail].include?(shape) ? "ok" : error
      "PARAM nestedHeader #{shape} #{name} #{result}"
    end
    assert_equal expected, ParameterProbe.nested_header_cases
  end

  def test_scoped_family_preserves_the_minor_name
    assert_equal "«x._@.y».rec", MiniLean::Inductive.append_name("«x._@.y»", "rec")
    assert_equal "PARAM scoped Tree._@.Demo._hyg.42 Tree.«_@».Demo._hyg.42.rec mk",
                 ParameterProbe.scoped_family
  end

  def test_anonymous_family_registers_and_reduces_the_root_recursor
    assert_equal [
      "PARAM root plain rec 1 false",
      "PARAM root nested rec 2 true",
      "PARAM root ctor duplicate rec true",
      "PARAM root same duplicate [anonymous] true",
      "PARAM root reserved duplicate rec false",
      "PARAM root quoted rec 1 false"
    ], ParameterProbe.root_cases

    parent = MiniLean::Prelude.new
    tree = const("[anonymous]")
    family = { "[anonymous]" => [sort(1), { "child" => tree }] }
    child = parent.add_decl_core(:inductive, families: family)
    refute parent.contains_constant?("rec")
    refute child.contains_constant?("[anonymous].rec")
    motive = lam(tree, const("Nat"))
    term = app(const("rec", 1), motive, nat(7), const("child"))
    assert_equal const("Nat"), child.kernel_whnf(child.infer(term))
    assert_equal nat(7), child.kernel_whnf(term)
  end

  def test_hypotheses_keep_name_components_and_drop_field_annotations
    rows = ParameterProbe.hypothesis_cases
    assert_equal 26, rows.size
    assert rows.all? { |row| row.end_with?("true false true") }
    assert_includes rows, "PARAM ih [anonymous] => _ih true false true"
    assert_includes rows, "PARAM ih _ => __ih true false true"
    assert_includes rows, "PARAM ih child.7 => child.7._ih true false true"
    assert_includes rows, "PARAM ih «7» => «7_ih» true false true"
    assert_includes rows, "PARAM ih «x._@.y» => «x._@.y_ih» true false true"
    assert_includes rows, "PARAM ih child.7._@.Demo._hyg.42 => child.7._ih._@.Demo._hyg.42 true false true"
    assert_includes rows, "PARAM ih _@.Demo._hyg.42 => _ih._@.Demo._hyg.42 true false true"
    assert_includes rows, "PARAM ih «» => _ih true false true"
    assert_includes rows, "PARAM ih «7»._@.Demo._hyg.42 => «7_ih»._@.Demo._hyg.42 true false true"
    assert_includes rows, "PARAM ih 7._@.Demo._hyg.42 => 7._ih._@.Demo._hyg.42 true false true"
    assert_includes rows, "PARAM ih tree._@.child._@.Demo._hyg.42 => tree._@.child_ih._@.Demo._hyg.42 true false true"
  end

  def test_nested_index_and_result_can_be_hidden_by_reduction
    expected = %w[plain alias beta tag let result].map do |label|
      "PARAM indexBox #{label} 1 2 3 true true"
    end
    assert_equal expected, ParameterProbe.index_box_cases
    assert_equal "PARAM indexBox mismatch mutually inductive types must live in the same universe",
                 ParameterProbe.nested_universe_error
  end

  def test_nested_parameters_are_discovered_through_constructor_fields
    assert_equal [
      "PARAM queue unused 1 2 2 ProbePhantom.mk",
      "PARAM queue used 2 3 4 ProbeBox.mk List.nil List.cons",
      "PARAM queue siblings 3 4 5 ProbeBox.mk ProbePhantom.mk List.nil List.cons",
      "PARAM queue shared 2 3 4 ProbeBox.mk List.nil List.cons"
    ], ParameterProbe.queue_cases
  end

  def test_constructor_shape_and_nested_capture_precede_header_checks
    rows = ParameterProbe.early_cases
    %w[duplicate wrapped unknown occupied].each do |label|
      assert_includes rows, "PARAM early #{label} invalid inductive datatype declaration, incorrect number of parameters"
    end
    assert_match(/nested inductive datatypes parameters cannot contain local variables/, rows.fetch(4))
    assert_match(/duplicate universe level parameter/, rows.fetch(5))
  end

  def test_exception_records_only_installed_members
    assert_equal [
      "PARAM snapshot unknown MissingSnap inductive inductive - - - -",
      "PARAM snapshot ctor SnapA.mk inductive inductive constructor - - -",
      "PARAM snapshot firstRec SnapA.rec inductive inductive constructor - constructor -",
      "PARAM snapshot lastRec SnapB.rec inductive inductive constructor - recursor constructor"
    ], ParameterProbe.snapshot_cases
  end

  def test_failed_group_rolls_back_but_diagnostic_retains_first_constructor
    checker = MiniLean::Prelude.new
    a, b = const("SnapA"), const("SnapB")
    families = { "SnapA" => [sort(1), { "shared" => pi(a, a) }],
                 "SnapB" => [sort(1), { "shared" => b }] }
    error = assert_raises(MiniLean::Error) { checker.inductive(families, unsafe: true) }
    env, name = error.kernel_arguments
    assert_equal "shared", name
    info = env.constant_info(name)
    assert_equal :unsafe, info.safety
    assert_equal "SnapA", info.details[:inductive]
    assert_equal 1, info.details[:fields]
    assert env.constant_info("SnapB").details[:recursive]
    assert_nil checker.find_constant("SnapA")
    assert_nil checker.find_constant("shared")
    checker.declare("shared", const("Nat"))
    assert_equal :constructor, env.constant_info("shared").kind
  end

  def test_nested_recursor_sharing_depends_on_structure_before_beta_reduction
    assert_equal [
      "PARAM containers same 1 2 3 false i/false i/false",
      "PARAM containers rename 1 2 3 false i/false i/false",
      "PARAM containers implicit 1 2 3 false i/false i/false",
      "PARAM containers beta 2 3 5 true x/false x/false",
      "PARAM containers different 2 3 5 true x/false x/false"
    ], ParameterProbe.container_cases
  end

  def test_unused_nested_parameter_needs_no_second_recursor
    assert_equal [
      "PARAM occupied unused ok",
      "PARAM occupied used QueueTree.rec_2 inductive constructor recursor recursor axiom - - - - - - -",
      "PARAM occupied siblings QueueTree.rec_2 inductive constructor recursor recursor axiom - - - - - - -",
      "PARAM occupied shared QueueTree.rec_2 inductive constructor recursor recursor axiom - - - - - - -"
    ], ParameterProbe.queue_cases(occupied: true)
  end

  def test_nested_parameter_cannot_capture_a_constructor_field
    assert ParameterProbe.nested_index?(nat(0))
    refute ParameterProbe.nested_index?(var(0))
  end

  def test_reserved_names_are_compared_by_component
    %i[header field].each do |label|
      refute ParameterProbe.reserved?("_nested", label)
      refute ParameterProbe.reserved?("_nested.X", label)
      refute ParameterProbe.reserved?("«_nested».X", label)
      refute ParameterProbe.reserved?("«_nested».«a.b»", label)
      refute ParameterProbe.reserved?("_nested.3", label)
      assert ParameterProbe.reserved?("«_nested.X»", label)
      assert ParameterProbe.reserved?("_nestedX", label)
      assert ParameterProbe.reserved?("Outer._nested.X", label)
    end
  end

  def test_reserved_projection_is_rejected_before_type_checking
    k = MiniLean::Checker.new
    %w[_nested.X «_nested».X].each do |name|
      field = proj(name, 0, nat(1))
      ctor = pi(field, const("Guarded"))
      error = assert_raises(MiniLean::Error) do
        k.inductive({ "Guarded" => [sort(1), { "make" => ctor }] })
      end
      assert_match(/reserved prefix/, error.message)
      assert_equal "make", error.details[:name]
    end
    assert k.declare("Guarded", sort(1))
  end

  def test_erased_universe_argument_must_be_the_declared_level
    k = MiniLean::Prelude.new
    field = app(lam(sort(1), const("Nat")), const("LevelTree", 0))
    ctor = pi(field, const("LevelTree", :u))
    family = [sort(1), { "LevelTree.mk" => ctor }]
    error = assert_raises(MiniLean::Error) { k.inductive({ "LevelTree" => family }, levels: [:u]) }
    assert_match(/invalid occurrence of datatype 'LevelTree'.*universe levels/, error.message)
    assert_raises(MiniLean::Error) { k.constant_info("LevelTree") }
  end

  def test_deep_annotations_keep_positivity_checks_and_recursive_hypotheses
    rows = ParameterProbe.field_cases.grep(/field deep/)
    assert_equal ["PARAM field deep false ok 3 true false",
                  "PARAM field deep true ok 3 true false",
                  "PARAM field deepNegative false arg #2 of 'FieldTree.mk' has a non positive occurrence of the datatypes being declared",
                  "PARAM field deepNegative true ok 2 true true"], rows
  end

  def test_common_parameters_are_extracted_before_universe_names_are_checked
    rows = ParameterProbe.priority_cases.to_h do |row|
      _, _, label, message = row.split(" ", 4)
      [label, message]
    end
    assert_match(/invalid empty/, rows.fetch("empty"))
    assert_match(/incorrect number of parameters/, rows.fetch("missing"))
    assert_equal rows.fetch("missing"), rows.fetch("wrapped")
    assert_match(/duplicate universe level parameter/, rows.fetch("valid"))
    assert_equal rows.fetch("valid"), rows.fetch("unknown")
    assert_match(/too big/, rows.fetch("large"))
    assert_match(/reserved prefix/, rows.fetch("reserved"))
  end

  def test_inductive_diagnostics_follow_kernel_order
    rows = ParameterProbe.invalid_cases
    assert_equal 11, rows.size
    assert_includes rows, "PARAM invalid end typeExpected"
    assert_includes rows, "PARAM invalid unknownBeforeDomain unknownConstant"
    assert_includes rows, "PARAM invalid large other invalid inductive datatype, number of parameters is too big"
    assert rows.grep(/invalid first/).all? { |row| row.include?("datatype 'Bad'") }
  end

  def test_erased_occurrences_are_checked_before_reduction
    [false, true].each do |unsafe|
      assert ParameterProbe.hidden?(:same, unsafe)
      refute ParameterProbe.hidden?(:other, unsafe)
      refute ParameterProbe.hidden?(:beta, unsafe)
    end
  end

  def test_reduction_after_shared_parameters
    assert ParameterProbe.wrapped?(:head, 0)
    refute ParameterProbe.wrapped?(:head, 1)
    [0, 1].each do |count|
      assert ParameterProbe.wrapped?(:tail, count)
      refute ParameterProbe.wrapped?(:ctor, count)
    end
  end

  def test_constructor_parameter
    assert ParameterProbe.accepts?(false, false)
    assert ParameterProbe.accepts?(true, false)
    refute ParameterProbe.accepts?(false, true)
    refute ParameterProbe.accepts?(true, true)
  end

  def test_mutual_parameters
    assert ParameterProbe.mutual?(false)
    refute ParameterProbe.mutual?(true)
  end
end
