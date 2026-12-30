# frozen_string_literal: true

require "open3"
require_relative "../lib/prelude"

module LocalContextSlotsProbe
  extend MiniLean::Terms
  module_function

  def ruby_rows
    nat = const("Nat")
    zero = ["nat", 0]
    x = ["fvar", :slot_x]
    y = ["fvar", :slot_y]
    z = ["fvar", :slot_z]
    w = ["fvar", :slot_w]
    empty = MiniLean::Context::LocalContext.empty
    initial = empty.mk_local_decl(x, "shared", nat)
                    .mk_let_decl(y, "shared", nat, zero)
                    .mk_local_decl(z, "z", nat)
    sparse = initial.erase(y)
    appended = sparse.mk_local_decl(w, "w", nat)
    tail_erased = appended.erase(w)
    last_erased = tail_erased.erase(z)
    fully_erased = last_erased.erase(x)
    missing = initial.erase(["fvar", :missing])

    hidden_context = empty.mk_let_decl(y, "hidden", nat, zero, nondep: true)
    hidden = hidden_context.get!(y)
    duplicate = empty.mk_local_decl(x, "first", nat).mk_local_decl(x, "second", nat)
    duplicate_erased = duplicate.erase(x)

    binding = empty.mk_local_decl(x, "x", nat).mk_let_decl(y, "y", nat, zero)
    unused_let = empty.mk_let_decl(y, "unused", nat, zero)
    names = empty.mk_local_decl(x, "shared", nat).mk_local_decl(y, "shared", nat)
    renamed_id = names.set_user_name(y, "new")
    renamed_name = names.rename_user_name("shared", "moved")
    unused_name = names.mk_local_decl(z, "shared_1", nat).get_unused_name("shared")
    aux = empty.mk_aux_decl(x, "aux", nat, "ModuleAux")
    erased_aux = aux.erase(x)
    updated = initial.set_type(x, ["sort", 1]).set_binder_info(x, :implicit).set_kind(z, :impl_detail)
    updated_let = initial.modify_local_decl(y) { |decl| decl.set_value(["nat", 1]).set_nondep(true) }
    modified_all = initial.modify_local_decls { |decl| decl.set_kind(:impl_detail) }
    modified_sparse = initial.erase(y).modify_local_decls { |decl| decl.set_kind(:impl_detail) }
    body = app(const("Nat.add"), x, y)
    let_body = bind(nat, zero, app(const("Nat.add"), var(1), var(0)), name: "y")
    expected_pi = pi(nat, let_body, name: "x")
    expected_lambda = lam(nat, let_body, name: "x")

    {
      "initial" => [initial.num_indices, initial.find?(x).index, initial.find?(y).index,
                    initial.find?(z).index],
      "sparse" => [sparse.num_indices, sparse.get_at?(0).index, sparse.get_at?(1),
                   sparse.get_at?(2).index, sparse.find?(y), sparse.find?(z).index,
                   sparse.find_from_user_name?("shared").index],
      "appended" => [appended.num_indices, appended.get_at?(1), appended.get_at?(3).index,
                     appended.find?(w).index],
      "trim" => [tail_erased.num_indices, last_erased.num_indices,
                 last_erased.get_fvar_ids.size],
      "empty" => [fully_erased.num_indices, fully_erased.empty?],
      "missing" => [missing.num_indices, missing.find?(x).index],
      "nondep" => [hidden.is_let, !hidden.value?.nil?, !hidden.value?(allow_nondep: true).nil?,
                   hidden_context.mk_pi([y], y) == bind(nat, zero, var(0), name: "hidden", nondep: true),
                   hidden_context.mk_pi([y], y, generalize_nondep_let: true) == pi(nat, var(0), name: "hidden"),
                   hidden_context.mk_pi([y], nat, remove_dead_let: true) == nat],
      "duplicate" => [duplicate.num_indices, duplicate.find?(x).index,
                      duplicate.get_at?(0).index, duplicate.get_at?(1).index],
      "duplicate-erased" => [duplicate_erased.num_indices, duplicate_erased.empty?,
                             duplicate_erased.get_at?(0).index, duplicate_erased.get_fvar_ids.size],
      "auxiliary" => [aux.num_indices, aux.get!(x).is_aux_decl?,
                      aux.get_aux_decl_full_name?(x), erased_aux.num_indices,
                      erased_aux.empty?, !erased_aux.get_aux_decl_full_name?(x).nil?],
      "names" => [names.find_from_user_name?("shared").index,
                  renamed_id.find_from_user_name?("shared").index,
                  renamed_id.find_from_user_name?("new").index,
                  renamed_name.find_from_user_name?("shared").index,
                  renamed_name.find_from_user_name?("moved").index, unused_name],
      "modify" => [updated.get!(x).type == ["sort", 1], updated.get!(x).binder_info == :implicit,
                   updated.get!(z).kind == :impl_detail,
                   updated_let.get!(y).value?(allow_nondep: true) == ["nat", 1],
                   updated_let.get!(y).nondep, modified_all.size,
                   modified_all.get!(z).kind == :impl_detail],
      "modify-sparse" => [modified_sparse.num_indices, modified_sparse.get_at?(1).nil?,
                          modified_sparse.size, modified_sparse.get!(z).kind == :impl_detail],
      "binding" => [binding.mk_pi([x, y], body) == expected_pi,
                    binding.mk_lambda([x, y], body) == expected_lambda],
      "dead-let" => [
        unused_let.mk_pi([y], nat, remove_dead_let: true) == nat,
        unused_let.mk_pi([y], nat) == bind(nat, zero, nat, name: "unused")
      ]
    }
  end

  def native_rows
    output, status = Open3.capture2e("lean", File.join(__dir__, "LocalContextSlots.lean"))
    raise "official LocalContext slot probe failed: #{output}" unless status.success?

    rows = output.lines.filter_map do |line|
      match = line.match(/^SLOT (\S+) (.+)$/)
      next unless match

      values = match[2].split.map do |value|
        case value
        when "none" then nil
        when "true" then true
        when "false" then false
        else
          value.match?(/\A-?\d+\z/) ? Integer(value) : value
        end
      end
      [match[1], values]
    end.to_h
    expected = %w[appended auxiliary binding dead-let duplicate duplicate-erased empty initial missing modify modify-sparse names nondep sparse trim]
    raise "Lean LocalContext slot labels differ: #{rows.keys.sort.inspect}" unless rows.keys.sort == expected

    rows
  end

  def compare!
    official = native_rows
    ruby = ruby_rows
    raise "LocalContext slot mismatch: Lean=#{official.inspect} Ruby=#{ruby.inspect}" unless official == ruby

    env = MiniLean::Prelude.new
    x = ["fvar", :kernel_local_x]
    y = ["fvar", :kernel_local_y]
    context = MiniLean::Context::LocalContext.empty
                              .mk_local_decl(x, "x", const("Nat"))
                              .mk_let_decl(y, "y", const("Nat"), nat(4))
    local_env = env.in_local_context(context)
    raise "context did not feed the kernel checker" unless local_env.kernel_check(x) == const("Nat")
    raise "let declaration did not reduce in the kernel checker" unless local_env.kernel_whnf(y) == nat(4)

    puts "LocalContext parity: #{official.size} Lean rows; sparse slots, declarations, erase and bindings match"
  end
end

LocalContextSlotsProbe.compare! if $PROGRAM_NAME == __FILE__
