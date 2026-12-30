# frozen_string_literal: true

require "open3"
require "json"
require "tempfile"
require_relative "../lib/prelude"
require_relative "module_replay"
require_relative "checked_bitvec"
require_relative "checked_char"

module Utf8Probe
  extend MiniLean::Terms
  module_function

  def data(bytes) = proj("Array", 0, proj("ByteArray", 0, bytes))

  def open_character(k)
    env = k.dup
    c = env.declare("unknownChar", const("Char"))
    result = env.kernel_whnf(app(const("String.utf8EncodeChar"), c))
    env.check(result, app(const("List", 0), const("UInt8")))
    yield result if block_given?
    _, args = spine(result)
    motive, no, yes, decision, proof = args
    terms = [result, motive[2][1], no[2], yes[2], decision, proof]
    names = terms.map { |expr| spine(expr).first.fetch(1) }
    "UTF8OPEN #{args.size} #{names.join(' ')}"
  end

  # 変数は番号で比較する。表示名だけを捨て、暗黙指定とメタデータは残す。
  def without_binder_names(term)
    return term unless term.is_a?(Array)
    if %w[lam pi].include?(term.first)
      return [term.first, without_binder_names(term[1]), without_binder_names(term[2]), term.fetch(4, "default")]
    end
    term.map { |part| without_binder_names(part) }
  end

  def lean_output
    source = File.read(File.join(__dir__, "Utf8.lean"), encoding: "UTF-8")
    export = File.read(File.join(__dir__, "Export.lean"), encoding: "UTF-8")
    Tempfile.create(["utf8", ".lean"]) do |script|
      dump = 'IO.println ("UTF8TREE " ++ (encodeTerm head).compress)'
      script.write(source.sub("open Lean") { export }.sub("-- UTF8_TREE", dump))
      script.flush
      Open3.capture2e("lean", script.path)
    end
  end

  def observe(k, code, xs)
    char = app(const("Char.ofNat"), nat(code))
    chars = app(const("List.cons", 0), const("Char"), char, xs)
    value = app(const("String.ofList"), chars)
    k.check(value, const("String"))
    head, fields = spine(k.whnf(value))
    record = head == const("String.ofByteArray") && fields.size == 2
    tail = data(proj("String", 0, value))
    bytes = []
    4.times do
      ctor, args = spine(k.whnf(tail))
      break unless ctor == const("List.cons", 0)
      byte = k.whnf(app(const("UInt8.toNat"), args.fetch(1)))
      raise "not a byte" unless byte.first == "nat"
      bytes << byte.last
      tail = args.fetch(2)
    end
    expected_tail = data(app(const("List.utf8Encode"), xs))
    [record, k.equal_terms?(tail, expected_tail), bytes]
  end

  # 定義的に等しくても証明の形は違い得るので、ここでは配列を直接比較する。
  def literal_proofs(k)
    ["", "a", "茶🍵"].flat_map do |text|
      char = const("Char")
      chars = app(const("List.nil", 0), char)
      text.codepoints.reverse_each do |code|
        chars = app(const("List.cons", 0), char, app(const("Char.ofNat"), nat(code)), chars)
      end
      bytes = app(const("List.utf8Encode"), chars)
      refl = app(const("rfl", 1), const("ByteArray"), bytes)
      expected = app(const("ByteArray.IsValidUTF8.intro"), bytes, chars, refl)
      field = proj("String", 1, ["str", text])
      proof = k.whnf(field)
      k.check(proof, k.infer(field))
      explicit = app(const("String.ofList"), chars)
      other = k.whnf(proj("String", 1, explicit))
      ["VALID #{text.length} #{proof == expected}",
       "EXPLICIT #{text.length} #{other == proof} #{k.equal_terms?(string(text), explicit)}"]
    end
  end

  def defined_string_recursors(k)
    n = const("Nat")
    motive = lam(const("String"), n)
    valid = app(const("ByteArray.IsValidUTF8"), var(0))
    minor = lam(const("ByteArray"), lam(valid, nat(7)))
    ["", "a", "茶🍵"].map do |text|
      term = app(const("String.rec", 1), motive, minor, string(text))
      k.check(term, n)
      "STRDEF #{text.length} #{k.kernel_whnf(term) == nat(7)}"
    end
  end

  def string_recursors
    k = MiniLean::Checker.new
    n, s = const("Nat"), const("String")
    %w[Nat Char].each { |name| k.polymorphic(name, [], sort(1)) }
    k.polymorphic("List", [:u], pi(sort(1), sort(1)))
    k.polymorphic("List.nil", [:u], pi(sort(1), app(const("List", 0), var(0))))
    k.inductive({ "String" => [sort(1), { "String.mk" => pi(n, s) }] })
    chars = app(const("List", 0), const("Char"))
    k.polymorphic("String.ofList", [], pi(chars, s))
    empty = app(const("List.nil", 0), const("Char"))
    cases = { literal: string(""), explicit: app(const("String.ofList"), empty),
              ctor: app(const("String.mk"), nat(0)) }
    cases.map do |label, major|
      term = app(const("String.rec", 1), lam(s, n), lam(n, nat(7)), major)
      k.check(term, n)
      result = k.kernel_whnf(term)
      "STRREC #{label} #{result == term} #{result == nat(7)}"
    end
  end

  def string_projections(k)
    text = const("String")
    k.polymorphic("unknownText", [], text) unless k.find_constant("unknownText")
    k.definition("knownText", text, string("abc"), hint: 1) unless k.find_constant("knownText")
    unknown = proj("String", 0, const("unknownText"))
    known = proj("String", 0, const("knownText"))
    literal = proj("String", 0, string("abc"))
    [[unknown, known], [known, unknown], [known, literal]].map do |a, b|
      k.kernel_check(a)
      k.kernel_check(b)
      "STRPROJ #{k.kernel_is_def_eq?(a, b)}"
    end
  end

  def neutral_string_eta(k)
    # 単独呼び出しと string_projections の後の呼び出しの両方を許す。
    k.polymorphic("unknownText", [], const("String")) unless k.find_constant("unknownText")
    neutral = const("unknownText")
    rebuilt = app(const("String.ofByteArray"), proj("String", 0, neutral), proj("String", 1, neutral))
    neutral_type = k.kernel_check(neutral)
    rebuilt_type = k.kernel_check(rebuilt)
    [k.kernel_is_def_eq?(neutral_type, rebuilt_type), k.kernel_is_def_eq?(neutral, rebuilt),
     k.kernel_is_def_eq?(rebuilt, neutral), k.kernel_is_def_eq?(neutral, string(""))]
  end

  def compare
    out, status = lean_output
    abort out unless status.success?
    recursors = out.lines.grep(/^STRREC /).map(&:strip)
    actual = string_recursors
    abort "Lean #{recursors} Ruby #{actual}" unless recursors == actual
    puts actual
    rows = out.lines.grep(/^UTF8 /)
    abort "incomplete UTF-8 checks" unless rows.size == 15
    k = MiniLean::Prelude.new
    projections = out.lines.grep(/^STRPROJ /).map(&:strip)
    abort "string projection mismatch" unless projections == string_projections(k)
    puts projections
    eta = out.lines.grep(/^STRETA /).map(&:strip)
    expected_eta = ["STRETA #{neutral_string_eta(k).join(' ')}"]
    abort "neutral String eta mismatch: #{eta.inspect} Ruby #{expected_eta.inspect}" unless eta == expected_eta
    puts eta
    expected = out.lines.grep(/^(VALID|EXPLICIT) /).map(&:strip)
    begin
      MiniLean::Checker.new.kernel_whnf(proj("String", 0, string("a")))
      abort "missing String.ofList accepted"
    rescue MiniLean::Error => e
      env, name = e.kernel_arguments
      raise unless e.kind == :unknownConstant && env.find_constant(name).nil?
      raise unless out.lines.map(&:strip).include?("BARESTR #{name}")
    end
    rows_core, = ModuleReplay.export("Init.Core")
    CheckedBitVec.compare(rows_core)
    CheckedChar.compare(rows_core, k)
    replay = ModuleReplay.new(ModuleReplay.merge_modules(rows_core))
    roots = %w[String.ofList Char.ofNat rfl]
    result = replay.run(roots: roots)
    abort "missing string dependencies" unless roots.all? { |name| result.fetch(name).first == "checked" }
    abort "unexpected Lean proof" unless expected.size == 6 && expected.none? { |row| row.include?("false") }
    defined_rows = out.lines.grep(/^STRDEF /).map(&:strip)
    tree = JSON.parse(out.lines.grep(/^UTF8TREE /).fetch(0).delete_prefix("UTF8TREE "))
    { textbook: k, replay: replay.checker }.each do |label, checker|
      actual = open_character(checker) do |result|
        abort "UTF8TREE mismatch in #{label}" unless without_binder_names(tree) == without_binder_names(result)
        puts "UTF8TREE #{label} matched"
      end
      abort "open character mismatch: #{actual}" unless out.lines.grep(/^UTF8OPEN /).map(&:strip) == [actual]
      puts actual
      abort "String.rec mismatch" unless defined_string_recursors(checker) == defined_rows
      abort "string proof mismatch" unless literal_proofs(checker) == expected
    end
    puts defined_rows
    puts expected
    k.assuming(app(const("List", 0), const("Char"))) do |xs|
      rows.each do |line|
        _, code, record, same, bytes = line.split
        result = observe(k, Integer(code), xs)
        expected = [record == "true", same == "true", JSON.parse(bytes)]
        abort "#{line.strip} Ruby #{result.inspect}" unless result == expected
        puts line
      end
    end
  end
end

Utf8Probe.compare if $PROGRAM_NAME == __FILE__
