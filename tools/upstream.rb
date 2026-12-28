# frozen_string_literal: true

require "digest"
require "json"
require "open3"
require "fileutils"
require_relative "../lib/prelude"

REV = "6be762c4573d467cf3159beda61a8e74cc269a36"
FILES = {
  "inductive1" => "4BD60687BCC407FACDA08823D786E6C23E2821D0B37E93A56B179F06CF209A98",
  "kernel1" => "3B5CD455A32C36637A8EE4BB7CCF314C2F68980475B7CFA46F940FA86ECF77B4",
  "kernel2" => "481564EC215E83D8082ACEF9062F0F33B3AFD576795BC3D57CF93899ADB94D7D",
  "etaFirst" => "EE87BED43A993B03265710924771AF59416AEE23C0CD9DE959C30FC648241380",
  "proofIrrelFVar" => "081FD9D960CF4064F00CC41969E3F6A5A6D828445AAA2756968F243D39926615",
  "eta" => "1483E40A55A550602FEF5FE06C3897ED1064C50E548C674C1180E2BFAB5E1C6E"
}.freeze

def fetch_source(name, hash)
  path = "tmp/#{name}.lean"
  url = "https://raw.githubusercontent.com/leanprover/lean4/#{REV}/tests/elab/#{name}.lean"
  system("curl", "-fsSL", "--retry", "2", url, "-o", path, exception: true) unless File.file?(path)
  abort "hash mismatch: #{name}" unless Digest::SHA256.file(path).hexdigest.upcase == hash
  File.read(path, encoding: "UTF-8")
end

# 型クラス辞書のうち、この入力で現れる Nat 専用の形だけを翻訳する。
def translate(tree)
  case tree
  in ["app", ["app", ["app", ["app", ["const", "HPow.hPow", [0, 0, 0]],
      ["const", "Nat", []]], ["const", "Nat", []]], ["const", "Nat", []]],
      ["app", ["app", ["app", ["const", "instHPow", [0, 0]], ["const", "Nat", []]],
      ["const", "Nat", []]], ["app", ["app", ["const", "instPowNat", [0]],
      ["const", "Nat", []]], ["const", "instNatPowNat", []]]]]
    ["const", "Nat.pow", []]
  in ["app", ["app", ["app", ["const", "OfNat.ofNat", [0]], ["const", "Nat", []]], n],
      ["app", ["const", "instOfNatNat", []], ^n]]
    translate(n)
  in ["app", ["app", ["const", "Add.add", [0]], ["const", "Nat", []]],
      ["const", "instAddNat", []]]
    ["const", "Nat.add", []]
  in ["app", ["app", ["app", ["app", ["const", "HAdd.hAdd", [0, 0, 0]],
      ["const", "Nat", []]], ["const", "Nat", []]], ["const", "Nat", []]],
      ["app", ["app", ["const", "instHAdd", [0]], ["const", "Nat", []]],
      ["const", "instAddNat", []]]]
    ["const", "Nat.add", []]
  in Array then tree.map { |child| translate(child) }
  in nil then raise "unsupported expression"
  else tree
  end
end

Dir.chdir(File.expand_path("..", __dir__))
FileUtils.mkdir_p("tmp")
sources = FILES.to_h { |name, hash| [name, fetch_source(name, hash)] }
names = %w[a1 a2 a3 c1 c2 aux1 aux2 aux3 aux4 aux5 p pAdd] + (2..10).map { |i| "tst#{i}" }
examples = %w[liftZero._proof_1 liftZero liftZero_mk quotientCases projectValue project_mk greeting subtypeEta etaIndexK utf8Bytes byteWrap scalarTea scalarOverflow scalarSurrogate Child Ignore arborCompute forestCount rowCount groveCount]
names.concat(examples)
commands = names.map { |name| "#eval dumpDecl `#{name} 0" }
commands += ["#eval dumpDecl `ex 0", "#eval dumpDecl `ex 1"]
families = %w[L1 L2]
exports = families.flat_map { |f| [f, "#{f}.nil", "#{f}.cons", "#{f}.rec"] }
commands.concat(exports.map { |name| "#eval dumpSignature `#{name}" })
signatures = %w[Quot Quot.mk Quot.lift Quot.ind Quot.sound Eq Eq.refl Eq.rec Nat.rec
                Subtype Subtype.mk Subtype.val Subtype.property List List.cons List.rec Bool.rec
                Array Array.mk Array.toList ByteArray ByteArray.mk ByteArray.data
                ByteArray.IsValidUTF8 ByteArray.IsValidUTF8.intro String String.ofByteArray
                String.isValidUTF8 String.toByteArray String.toUTF8 String.ofList List.utf8Encode
                UInt8 UInt8.ofBitVec UInt8.toBitVec UInt8.ofNat UInt8.toNat
                BitVec BitVec.ofFin BitVec.toFin BitVec.toNat BitVec.ofNat
                Fin Fin.val Char Char.val Char.ofNat Char.toNat]
tree = %w[Arbor Arbor.leaf Arbor.node Arbor.label Arbor.rec]
indexed = %w[Row Row.nil Row.cons Row.rec Forest Forest.leaf Forest.node Forest.rec Forest.rec_1]
bags = %w[EvenBag EvenBag.nil EvenBag.push EvenBag.rec OddBag OddBag.push OddBag.rec
          Grove Grove.tip Grove.fork Grove.rec Grove.rec_1 Grove.rec_2]
commands.concat(bags.map { |name| "#eval dumpSignature `#{name}" })
commands.concat(indexed.map { |name| "#eval dumpSignature `#{name}" })
commands.concat(tree.map { |name| "#eval dumpSignature `#{name}" })
commands << "#eval dumpProof `ex"
commands.concat(signatures.map { |name| "#eval dumpSignature `#{name}" })
parts = ["import Lean.CoreM", sources["inductive1"].split("universe u v").first,
         sources["etaFirst"], sources["proofIrrelFVar"],
         sources["kernel1"].lines.grep(/^def a[123] /),
         sources["kernel2"].lines.grep(/^def c[12] /),
         sources["eta"].lines.grep(/^def aux/),
         File.read("tools/Cases.lean", encoding: "UTF-8"),
         File.read("tools/Export.lean", encoding: "UTF-8"), commands]
File.write("tmp/Run.lean", parts.join("\n"), encoding: "UTF-8")
out, status = Open3.capture2e("lean", "tmp/Run.lean")
abort out unless status.success?
rows = out.lines.grep(/^EXPORT /).map { |line| JSON.parse(line.delete_prefix("EXPORT ")) }
abort "unexpected declarations" unless rows.map(&:first) == names + %w[ex ex] + exports + bags + indexed + tree + ['ex'] + signatures

checker = MiniLean::Prelude.new
require_relative "signature"
rows.pop(signatures.size).each do |row|
  name, type, params = row
  signature = Signature.new(name, translate(type), params)
  signature.compare(checker)
  puts "signature #{signature.name}"
end

Signature.new(*rows.pop).replay(checker)
puts "polymorphic ex"

arbor = rows.pop(tree.size).map { |row| Signature.new(*row) }
name, type, params = rows.pop
auxiliary = Signature.new(name, translate(type), params)
rows.pop(indexed.size - 1).each_slice(4) do |group|
  family, first, second, rec = group.map do |name, type, params|
    Signature.new(name, translate(type), params)
  end
  ctors = { first.name => first.type, second.name => second.type }
  if family.name == "Row"
    checker.inductive({ family.name => [family.type, ctors] }, parameters: 1)
  else
    checker.nested_inductive(family.name, family.type, ctors)
  end
  rec.compare(checker)
  puts "matched #{rec.name}"
end

auxiliary.compare(checker)
puts "matched Forest.rec_1"

bag_types = rows.pop(bags.size).to_h { |row| [row.first, Signature.new(*row)] }
def family_spec(types, name, cases)
  constructors = cases.to_h do |suffix|
    ctor = "#{name}.#{suffix}"
    [ctor, types.fetch(ctor).type]
  end
  [types.fetch(name).type, constructors]
end

group = { "EvenBag" => family_spec(bag_types, "EvenBag", %w[nil push]),
          "OddBag" => family_spec(bag_types, "OddBag", %w[push]) }
checker.inductive(group, parameters: 1)
checker.nested_inductive("Grove", *family_spec(bag_types, "Grove", %w[tip fork]))
%w[EvenBag.rec OddBag.rec Grove.rec Grove.rec_1 Grove.rec_2].each do |name|
  bag_types.fetch(name).compare(checker)
  puts "matched #{name}"
end

declarations = rows.pop(exports.size).to_h { |row| [row.first, Signature.new(*row)] }
families.each do |family|
  definition = declarations.fetch(family)
  ctors = %w[nil cons].to_h do |suffix|
    name = "#{family}.#{suffix}"
    [name, declarations.fetch(name).type]
  end
  checker.inductive({ family => [definition.type, ctors] }, parameters: 1, levels: definition.params)
  rec = "#{family}.rec"
  declarations.fetch(rec).compare(checker)
  puts "matched #{rec}"
end

rows.each_with_index do |(name, type, value), index|
  if name == "arborCompute"
    constructors = arbor[1...-1].to_h { |ctor| [ctor.name, ctor.type] }
    checker.inductive({ arbor.first.name => [arbor.first.type, constructors] })
    arbor.last.compare(checker)
    puts "matched Arbor.rec"
  end
  key = name == "ex" ? "ex#{index - names.size}" : name
  axiom = %w[p pAdd].include?(name)
  checker.declare(key, translate(type), axiom ? nil : translate(value))
  origin = examples.include?(name) ? "lesson" : "upstream"
  puts "#{origin} #{axiom ? 'assumed' : 'checked'} #{key}"
end

checks = sources.values.join("\n").scan(/info: (a1|c1) =\?= (\w+) := (true|false)/)
abort "missing comparisons" unless checks.size == 3
checks.each do |a, b, expected|
  actual = checker.equal_terms?(checker.const(a), checker.const(b))
  abort "mismatch #{a} #{b}" unless actual.to_s == expected
  puts "#{a} =?= #{b} -> #{actual}"
end
