# frozen_string_literal: true

require "open3"
require_relative "../lib/prelude"

module DefEqProbe
  extend MiniLean::Terms
  module_function

  def row(k, label, a, b)
    result = begin
      k.kernel_is_def_eq?(a, b)
    rescue MiniLean::Error
      "error"
    end
    "DEFEQ #{label} #{result} #{k.kernel_is_def_eq_guarded?(a, b)}"
  end

  def simple_cases(k, label)
    x = const("Absent")
    zero = nat(0)
    identity = lam(sort(:u), lam(var(0), var(0)))
    yes = const("Bool.true")
    extra = const("Bool.true", 0)
    same_nat = app(const("Nat.beq"), zero, zero)
    pairs = { same: [x, x], unknown: [x, zero], reverse: [zero, x],
              boolLeft: [extra, yes], boolRight: [yes, extra],
              boolReduce: [same_nat, extra], boolReverse: [extra, same_nat],
              boolFalse: [const("Bool.false", 0), const("Bool.false")],
              natural: [zero, nat(1)], strings: [["str", "a"], ["str", "b"]], mixed: [["str", "a"], zero],
              level: [const("eagerReduce", :u), identity], constructor: [zero, const("Nat.zero")] }
    pairs.map { |name, (a, b)| row(k, "#{label}.#{name}", a, b) }
  end

  def eta_cases(k)
    k.inductive({ "Unit" => [sort(1), { "Unit.unit" => const("Unit") }] })
    families = [
      ["Token", "token", pi(sort(1), sort(1)), pi(sort(1), app(const("Token"), var(0))), 1],
      ["Wrapped", "wrap", sort(1), pi(const("Unit"), const("Wrapped")), 0],
      ["Counted", "count", sort(1), pi(const("Nat"), const("Counted")), 0],
      ["Dep", "dep", sort(2), pi(sort(1), pi(var(0), const("Dep"))), 0]
    ]
    rows = []
    families.each do |name, fn, type, signature, params|
      ctor = "#{name}.mk"
      k.inductive({ name => [type, { ctor => signature }] }, parameters: params)
      k.declare(fn, signature)
      rows << row(k, ctor, const(ctor), const(fn))
      rows << row(k, "#{ctor}.reverse", const(fn), const(ctor))
    end
    %w[Unit Nat].each do |ty|
      rows << row(k, "Dep.#{ty}", app(const("Dep.mk"), const(ty)), app(const("dep"), const(ty)))
    end
    rows
  end

  def string_cases(k)
    type = k.infer(const("String.ofList"))
    hidden = k.add_decl_without_checking(:axiom, name: "String.ofList", type: type)
    char = const("Char")
    tail = app(const("List.nil", 0), char)
    item = app(const("Char.ofNat"), nat(33590))
    chars = app(const("List.cons", 0), char, item, tail)
    explicit = app(const("String.ofList"), chars)
    raise "unexpected unfolding" unless hidden.kernel_whnf(explicit) == explicit
    extended = hidden.add_decl_core(:axiom, name: "otherString", type: type)
    rows = [
      row(hidden, "string.forward", string("茶"), explicit),
      row(hidden, "string.reverse", explicit, string("茶")),
      row(hidden, "string.different", string("a"), explicit),
      row(hidden, "string.empty", string(""), app(const("String.ofList"), tail)),
      row(extended, "string.other", string("茶"), app(const("otherString"), chars))
    ]
    text = string("A\0🍵".b)
    { nul: [65, 0, 127861], prefix: [65], skip: [65, 127861] }.each do |label, codes|
      values = codes.reverse_each.reduce(tail) do |rest, code|
        app(const("List.cons", 0), char, app(const("Char.ofNat"), nat(code)), rest)
      end
      rows << row(hidden, "string.#{label}", text, app(const("String.ofList"), values))
    end
    rows
  end

  def focused_cases
    k = MiniLean::Checker.new
    n = const("Nat")
    k.inductive({ "Nat" => [sort(1), { "Nat.zero" => n, "Nat.succ" => pi(n, n) }] })
    k.inductive({ "Unit" => [sort(1), { "Unit.unit" => const("Unit") }] })
    k.inductive({ "OneField" => [sort(1), { "OneField.mk" => pi(n, const("OneField")) }] })
    one = const("oneField")
    k.declare("oneField", const("OneField"))
    eta_record = app(const("OneField.mk"), proj("OneField", 0, one))
    rows = [row(k, "record.eta", one, eta_record),
            row(k, "record.eta.reverse", eta_record, one),
            row(k, "record.mismatch", one, app(const("OneField.mk"), nat(0)))]
    k.declare("unitA", const("Unit"))
    k.declare("unitB", const("Unit"))
    rows << row(k, "unit.values", const("unitA"), const("unitB"))
    k.declare("ProofP", sort(0))
    k.declare("ProofQ", sort(0))
    k.declare("proofA", const("ProofP"))
    k.declare("proofB", const("ProofP"))
    k.declare("proofOther", const("ProofQ"))
    rows << row(k, "proof.irrel", const("proofA"), const("proofB"))
    k.definition("ProofAlias", sort(0), const("ProofP"))
    k.declare("proofAlias", const("ProofAlias"))
    rows << row(k, "proof.alias", const("proofA"), const("proofAlias"))
    rows << row(k, "proof.differentType", const("proofA"), const("proofOther"))
    fn_type = pi(n, n)
    k.declare("etaFn", fn_type)
    eta_fn = lam(n, app(const("etaFn"), var(0)))
    rows << row(k, "function.eta", const("etaFn"), eta_fn)
    k.definition("etaId", fn_type, lam(n, var(0)))
    wrapped_eta = lam(n, app(const("etaId"), app(const("etaFn"), var(0))))
    rows << row(k, "function.eta.afterBeta", const("etaFn"), wrapped_eta)
    mismatch = lam(n, app(const("etaFn"), app(const("Nat.succ"), var(0))))
    rows << row(k, "function.eta.mismatch", const("etaFn"), mismatch)
    rows
  end

  def major_cases
    k = MiniLean::Prelude.new
    n = const("Nat")
    p = const("AtZero")
    k.inductive({ "AtZero" => [pi(n, sort(0)), { "AtZero.intro" => app(p, nat(0)) }] })
    k.declare("zeroProof", app(p, nat(0)))
    k.declare("oneProof", app(p, nat(1)))
    motive = lam(n, lam(app(p, var(0)), n))
    rec = app(const("AtZero.rec", 1), motive, nat(9))
    cases = { zero: [0, "zeroProof"], one: [1, "oneProof"], wrongIndex: [1, "zeroProof"],
              wrongProof: [0, "oneProof"], missing: [0, "AbsentProof"] }
    rows = cases.map do |label, (index, proof)|
      term = app(rec, nat(index), const(proof))
      result = k.kernel_whnf(term)
      answer = result == nat(9) ? "nine" : (result == term ? "stuck" : "other")
      "MAJOR #{label} #{answer}"
    rescue MiniLean::Error
      "MAJOR #{label} error"
    end
    hole = ["mvar", "hole"]
    erase = lam(n, nat(0))
    hidden = app(erase, hole)
    universe = app(lam(sort([:mvar, "u"]), nat(0)), n)
    indices = { plain: nat(0), hole: hole, erased: hidden, tagged: ["mdata", {}, hidden],
                let: bind(n, hole, nat(0)), closed: app(erase, nat(0)),
                universe: universe, argument: nat(0) }
    indices.each do |label, index|
      supplied = label == :argument ? hole : nat(0)
      term = app(rec, supplied, var(0))
      result = k.kernel_whnf(term, [app(p, index)])
      answer = result == nat(9) ? "nine" : (result == term ? "stuck" : "other")
      rows << "MAJOR index.#{label} #{answer}"
    rescue MiniLean::Error
      rows << "MAJOR index.#{label} error"
    end
    param = const("ParamZero")
    ctor = pi(n, app(param, var(0), nat(0)))
    k.inductive({ "ParamZero" => [pi(n, pi(n, sort(0))), { "ParamZero.intro" => ctor }] }, parameters: 1)
    family = app(param, hole)
    param_motive = lam(n, lam(app(family, var(0)), n))
    call = app(const("ParamZero.rec", 1), hole, param_motive, nat(9), nat(0), var(0))
    rows << "MAJOR parameter #{k.kernel_whnf(call, [app(family, nat(0))]) == nat(9)}"
    truth = k.declare("True", sort(0))
    box = const("ProofBox")
    k.inductive({ "ProofBox" => [sort(0), { "ProofBox.mk" => pi(truth, box) }] })
    boxed = k.declare("boxed", box)
    term = app(const("ProofBox.rec", 1), lam(box, n), lam(truth, nat(9)), boxed)
    rows << "MAJOR box #{k.kernel_whnf(term) == nat(9)}"
    intro = k.declare("True.intro", truth)
    step = lam(n, lam(n, var(0)))
    [[], [1], [1, 0]].each do |levels|
      box_rec = app(const("ProofBox.rec", *levels), lam(box, n), lam(truth, nat(9)))
      terms = {
        nat: app(const("Nat.rec", *levels), lam(n, n), nat(9), step, nat(0)),
        k: app(const("AtZero.rec", *levels), motive, nat(9), nat(0), const("zeroProof")),
        eta: app(box_rec, boxed), ctor: app(box_rec, app(const("ProofBox.mk"), intro))
      }
      terms.each do |label, expr|
        checked = begin
          k.infer(expr)
          true
        rescue MiniLean::Error
          false
        end
        value = k.kernel_whnf(expr)
        answer = value == nat(9) ? "nine" : (value == expr ? "stuck" : "other")
        rows << "MAJOR levels #{label} #{levels.size} #{checked} #{answer}"
      end
    end
    rows
  end

  def deep_metadata
    k = MiniLean::Prelude.new
    annotate = lambda do |flag, n|
      data = [["flag", { "ofBool" => { "v" => flag } }]]
      2048.times.reduce(nat(n)) { |body, _| ["mdata", data, body] }
    end
    left = annotate.call(true, 7)
    check = k.kernel_check(left) == const("Nat")
    reduce = k.kernel_whnf(left) == nat(7)
    { same: annotate.call(false, 7), other: annotate.call(false, 8), bare: nat(7) }.map do |label, right|
      "META #{label} #{check} #{reduce} #{k.kernel_is_def_eq?(left, right)}"
    end
  end

  def deep_projection
    k = MiniLean::Checker.new
    name = "ProjectionLoop"
    type = const(name)
    k.inductive({ name => [sort(1), { "ProjectionLoop.mk" => pi(type, type) }] })
    value = k.declare("loopValue", type)
    term = 2048.times.reduce(value) { |child, _| proj(name, 0, child) }
    "PROJ deep #{k.infer(term) == type} #{k.kernel_whnf(term).equal?(term)}"
  end

  def byte_cases
    cases = { empty: [], embedded: [65, 0, 240, 159, 141, 181], badLead: [255],
              overlong: [192, 128], surrogate: [237, 160, 128],
              truncated: [240, 159], max: [244, 143, 191, 191], aboveMax: [244, 144, 128, 128] }
    cases.map do |label, bytes|
      codes = begin
        string(bytes.pack("C*")).last.codepoints
      rescue MiniLean::Error
        nil
      end
      "UTF8INPUT #{label} #{!codes.nil?} #{codes || []}"
    end
  end

  def compare
    out, status = Open3.capture2e("lean", File.join(__dir__, "DefEq.lean"))
    abort out unless status.success?
    official = out.lines.grep(/^DEFEQ /).map(&:strip)
    inputs = out.lines.grep(/^UTF8INPUT /).map(&:strip)
    abort "UTF-8 input mismatch: #{inputs} vs #{byte_cases}" unless inputs == byte_cases
    puts inputs
    abort "metadata mismatch" unless out.lines.grep(/^META /).map(&:strip) == deep_metadata
    abort "deep projection mismatch" unless out.lines.grep(/^PROJ /).map(&:strip) == [deep_projection]
    majors = out.lines.grep(/^MAJOR /).map(&:strip)
    abort "major premise mismatch: #{majors}" unless majors == major_cases
    puts majors
    k = MiniLean::Prelude.new
    ruby = simple_cases(MiniLean::Checker.new, "bare") + simple_cases(k, "full") + eta_cases(k)
    ruby.concat(focused_cases)
    ruby.concat(string_cases(k))
    body = 2048.times.reduce(var(2048)) { |term, _| lam(sort(0), term) }
    expected = 2048.times.reduce(const("True")) { |term, _| lam(sort(0), term) }
    ruby << row(k, "beta.deep", app(lam(sort(0), body), const("True")), expected)
    lets = 2048.times.reduce(nat(0)) { |term, _| bind(const("Nat"), nat(1), term) }
    ruby << row(k, "let.deep", lets, nat(0))
    unless official == ruby
      index = (0...[official.size, ruby.size].min).find { |i| official[i] != ruby[i] }
      abort "DEFEQ order/value mismatch at #{index}: Lean=#{official[index].inspect}, Ruby=#{ruby[index].inspect}; " \
            "Lean only: #{official - ruby}, Ruby only: #{ruby - official}"
    end
    puts official
  end
end

DefEqProbe.compare if $PROGRAM_NAME == __FILE__
