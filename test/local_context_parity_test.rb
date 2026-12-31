# frozen_string_literal: true

require "minitest/autorun"
require_relative "../tools/local_context_parity_probe"
require_relative "../tools/local_context_slots_probe"
require_relative "../tools/local_context_native_probe"

class LocalContextParityTest < Minitest::Test
  def test_local_context_kernel_results
    expected = {
      "shadowed" => [true, true, false],
      "anonymousInternal" => [true, true, true],
      "unknown" => [true, true, true],
      "letDependent" => [true, true, true],
      "letNondep" => [true, true, true],
      "dependentLet" => [true, true, true],
      "projectionLocal" => [true, true, true],
      "projectionLet" => [true, true, true],
      "projectionInvalid" => [true, true, true],
      "projectionInvalidVsValid" => [true, true, false]
    }

    assert_equal expected, LocalContextParityProbe.rows
  end

  def test_indexed_slots_and_declaration_operations_match_lean
    assert_output(/LocalContext parity: 17 Lean rows/) { LocalContextSlotsProbe.compare! }
  end

  def test_structured_name_components_and_legacy_names_remain_distinct
    name = MiniLean::Names::StructuredName
    dotted = name.str(name.anonymous, "a.b")
    nested = name.str(name.str(name.anonymous, "a"), "b")
    context = MiniLean::Context::LocalContext.empty
                      .mk_local_decl(:dotted, dotted, ["const", "Nat"])
                      .mk_local_decl(:legacy, "a.b", ["const", "Nat"])

    refute_equal dotted, nested
    assert_equal 0, context.find_from_user_name?(dotted).index
    assert_equal 1, context.find_from_user_name?("a.b").index
    assert_raises(ArgumentError) { name.num(name.anonymous, -1) }
    assert_raises(ArgumentError) { dotted.append_index_after(-1) }
    assert_equal dotted, name.add_macro_scope(name.str(name.anonymous, "ctx"), dotted, 2).erase_macro_scopes
    bound = MiniLean::Context::LocalContext.empty.mk_local_decl(:bound, dotted, ["const", "Nat"])
    assert_equal dotted, bound.mk_pi([:bound], ["const", "Nat"])[3]
  end

  def test_slot_lookup_rejects_ruby_negative_indices
    context = MiniLean::Context::LocalContext.empty
    assert_raises(IndexError) { context.get_at?(-1) }
    assert_raises(IndexError) { context.get_at?(0) }
  end

  def test_binding_metadata_and_empty_fvar_lists
    type = ["const", "Nat"]
    binder_names = { default: "default", implicit: "implicit", :strictImplicit => "strictImplicit",
                     :instImplicit => "instImplicit" }
    binder_names.each do |info, term_name|
      fvar = ["fvar", :x]
      context = MiniLean::Context::LocalContext.empty.mk_local_decl(fvar, "shown", type, binder_info: info)
      declaration = context.get!(:x)
      assert_equal info, declaration.binder_info
      stored_info = term_name
      [context.mk_lambda([fvar], fvar), context.mk_pi([fvar], fvar)].each do |term|
        stored_info.nil? ? assert_nil(term[4]) : assert_equal(stored_info, term[4])
      end
    end
    body = ["const", "Nat.zero"]
    empty = MiniLean::Context::LocalContext.empty
    assert_equal body, empty.mk_lambda([], body)
    assert_equal body, empty.mk_pi([], body)

    type_id = ["fvar", :type]
    value_id = ["fvar", :value]
    dependent = empty.mk_local_decl(type_id, "T", type).mk_local_decl(value_id, "x", type_id)
    assert_equal ["lam", type, ["lam", ["var", 0], ["var", 0], "x", "default"], "T", "default"],
      dependent.mk_lambda([type_id, value_id], value_id)
  end

  def test_direct_cpp_local_ctx_header_probe
    binary = File.expand_path("../tmp/local_context_native.exe", __dir__)
    skip "build tools/local_context_native_probe.rb first" unless File.file?(binary)

    assert_output(/LocalContext C\+\+\/Ruby matched: 15 public rows plus internal Rec declaration\/lambda\/pi/) do
      LocalContextNativeProbe.compare!(binary: binary)
    end
  end

  def test_internal_rec_marker_uses_explicit_non_public_interface
    empty = MiniLean::Context::LocalContext.empty
    fvar = ["fvar", :rec]
    type = ["const", "Nat"]
    assert_raises(MiniLean::Error) { empty.mk_local_decl(fvar, "rec", type, binder_info: :rec) }
    context = empty.mk_internal_local_decl(fvar, "rec", type, binder_info: :rec)
    assert_equal ["lam", type, ["var", 0], "rec", "rec"], context.mk_internal_lambda([fvar], fvar)
    assert_equal ["pi", type, ["var", 0], "rec", "rec"], context.mk_internal_pi([fvar], fvar)
    assert_raises(MiniLean::Error) { context.mk_lambda([fvar], fvar) }
    assert_raises(MiniLean::Error) { context.mk_pi([fvar], fvar) }
    assert_raises(MiniLean::Error) { context.get!(fvar).set_binder_info(:rec) }
    assert_raises(MiniLean::Error) do
      empty.lam(type, ["var", 0], name: "rec", info: :rec)
    end
    checker = MiniLean::Checker.new
    error = assert_raises(MiniLean::Error) do
      checker.kernel_infer_type(["lam", ["sort", 1], ["var", 0], "rec", "rec"])
    end
    assert_equal "invalid binder", error.message
  end
end
