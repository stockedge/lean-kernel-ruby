# frozen_string_literal: true

require "open3"
require_relative "../lib/prelude"

module LocalContextNativeProbe
  extend MiniLean::Terms
  module_function

  LABELS = {
    "declaration fields and mk_ref" => 1,
    "lookup by name and fvar" => 2,
    "let value accessor" => 4,
    "lambda binder metadata" => 8,
    "forall binder metadata" => 16,
    "remove unused let" => 32,
    "retain used-shape let" => 64,
    "missing declaration lookup" => 128,
    "all binder info variants" => 256,
    "empty binding list" => 512,
    "dependent binder ordering" => 1024,
    "outer binder shape" => 2048,
    "inner binder shape" => 4096,
    "inner domain reference" => 8192,
    "body reference" => 16384
  }.freeze

  def ruby_rows
    type = const("Nat")
    value = ["nat", 0]
    id = ["fvar", :localCtxId]
    user = "displayName"
    ctx = MiniLean::Context::LocalContext.empty.mk_local_decl(id, user, type, binder_info: :implicit)
    decl = ctx.get!(id)
    lambda = ctx.mk_lambda([id], id)
    pi = ctx.mk_pi([id], id)
    let_id = ["fvar", :localCtxLetId]
    let_ctx = ctx.mk_let_decl(let_id, "localCtxLet", type, value)
    let_decl = let_ctx.get!(let_id)
    dead_id = ["fvar", :localCtxDeadId]
    dead_ctx = MiniLean::Context::LocalContext.empty.mk_let_decl(dead_id, "dead", type, value)
    unused = const("Nat.zero")
    binder_names = { default: "default", implicit: "implicit", :strictImplicit => "strictImplicit",
                     :instImplicit => "instImplicit" }
    binder_infos = binder_names.all? do |info, term_name|
      variant = MiniLean::Context::LocalContext.empty.mk_local_decl(:variant, "binderUser", type,
                                                                    binder_info: info)
      variant_decl = variant.get!(:variant)
      fvar = ["fvar", :variant]
      bound_lambda = variant.mk_lambda([fvar], fvar)
      bound_pi = variant.mk_pi([fvar], fvar)
      stored_info = term_name
      variant_decl.binder_info == info && bound_lambda[4] == stored_info && bound_pi[4] == stored_info
    end
    type_id = ["fvar", :localCtxType]
    value_id = ["fvar", :localCtxValue]
    dependent = MiniLean::Context::LocalContext.empty.mk_local_decl(type_id, "T", type)
      .mk_local_decl(value_id, "x", type_id)
    dependent_lambda = dependent.mk_lambda([type_id, value_id], value_id)
    dependent_expected = lam(type, lam(var(0), var(0), name: "x"), name: "T")
    dependent_inner = dependent_lambda[2]

    {
      "declaration fields and mk_ref" => decl.index == 0 && decl.fvar_id == :localCtxId &&
        decl.user_name == user && decl.type == type && decl.value.nil? &&
        decl.binder_info == :implicit && decl.to_expr == id,
      "lookup by name and fvar" => ctx.find_local_decl(id).equal?(decl) &&
        ctx.get_local_decl(id).index == 0 && ctx.get_type(id) == type,
      "let value accessor" => let_decl.index == 1 && let_decl.value? == value &&
        let_decl.binder_info == :default && let_ctx.get_local_decl(let_id).user_name == "localCtxLet",
      "lambda binder metadata" => lambda == lam(type, var(0), name: user, info: :implicit),
      "forall binder metadata" => pi == self.pi(type, var(0), name: user, info: :implicit),
      "remove unused let" => dead_ctx.mk_pi([dead_id], unused, remove_dead_let: true) == unused,
      "retain used-shape let" => dead_ctx.mk_pi([dead_id], unused) ==
        bind(type, value, unused, name: "dead"),
      "missing declaration lookup" => ctx.find_local_decl(["fvar", :notPresent]).nil?,
      "all binder info variants" => binder_infos,
      "empty binding list" => ctx.mk_lambda([], value) == value && ctx.mk_pi([], value) == value,
      "dependent binder ordering" => dependent_lambda == dependent_expected,
      "outer binder shape" => dependent_lambda[0] == "lam" && dependent_lambda[1] == type &&
        dependent_lambda[3] == "T",
      "inner binder shape" => dependent_inner[0] == "lam" && dependent_inner[3] == "x",
      "inner domain reference" => dependent_inner[1] == var(0),
      "body reference" => dependent_inner[2] == var(0)
    }
  end

  def compare!(binary: ENV.fetch("LEAN_LOCAL_CONTEXT_NATIVE", File.expand_path("../tmp/local_context_native.exe", __dir__)))
    raise "native LocalContext probe missing; build with tools/build_local_context_native.ps1" unless File.file?(binary)

    output, status = Open3.capture2e(binary)
    raise "native LocalContext probe failed (#{status.exitstatus}): #{output}" unless status.success?
    match = output.match(/^LOCALCTX (\d+)\s*$/) or raise "missing native LocalContext signature: #{output}"
    native_mask = match[1].to_i
    rec_match = output.match(/^LOCALCTXREC (\d+)\s*$/) or raise "missing native LocalContext Rec result: #{output}"
    native_rec_mask = rec_match[1].to_i
    ruby = ruby_rows
    LABELS.each do |label, bit|
      native = (native_mask & bit) != 0
      expected = ruby.fetch(label)
      raise "LocalContext #{label} mismatch: C++=#{native} Ruby=#{expected} mask=#{native_mask}" unless native == expected
    end
    raise "unexpected C++ LocalContext bits: #{native_mask}" unless native_mask == LABELS.values.sum
    rec_supported = begin
      type = const("Nat")
      context = MiniLean::Context::LocalContext.empty.mk_internal_local_decl(
        :rec, "rec", type, binder_info: :rec
      )
      fvar = ["fvar", :rec]
      declaration = context.get!(:rec)
      context.mk_internal_lambda([fvar], fvar) == ["lam", type, var(0), "rec", "rec"] &&
        context.mk_internal_pi([fvar], fvar) == ["pi", type, var(0), "rec", "rec"] &&
        declaration.binder_info == :rec
    rescue MiniLean::Error
      false
    end
    unless native_rec_mask == 7 && rec_supported
      raise "internal Rec boundary changed: C++ mask=#{native_rec_mask} Ruby representable=#{rec_supported}"
    end
    puts "LocalContext C++/Ruby matched: #{LABELS.size} public rows plus internal Rec declaration/lambda/pi"
    true
  end
end

LocalContextNativeProbe.compare! if $PROGRAM_NAME == __FILE__
