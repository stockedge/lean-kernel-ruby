# frozen_string_literal: true

require "digest"
require "json"
require "open3"
require "fileutils"
require_relative "../lib/prelude"

REV = "6be762c4573d467cf3159beda61a8e74cc269a36"
FILES = {
  "kernelMaxRecDepth" => "D5BAF45093A60C23B04747464744B480F9CF429132B7F3AE2531A29FB016D7FF",
  "kernelInterrupt" => "7836AC7748B86FDB496BF9A27282B97EA0BAC7B0FD30629267518AD77A209D20",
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

Dir.chdir(File.expand_path("..", __dir__))
FileUtils.mkdir_p("tmp")
sources = FILES.to_h { |name, hash| [name, fetch_source(name, hash)] }
names = %w[a1 a2 a3 c1 c2 aux1 aux2 aux3 aux4 aux5 p pAdd] + (2..10).map { |i| "tst#{i}" }
examples = %w[liftZero._proof_1 liftZero liftZero_mk quotientCases projectValue project_mk greeting subtypeEta etaIndexK utf8Bytes byteWrap scalarTea scalarOverflow scalarSurrogate Child Ignore arborCompute forestCount rowCount groveCount treeCount largePower largeAlias discardArg largeSame discarded offsetLarge offsetOpen offsetShift]
names.concat(examples)
commands = names.map { |name| "#eval dumpDecl `#{name} 0" }
commands += ["#eval dumpDecl `ex 0", "#eval dumpDecl `ex 1"]
require_relative "family_block"
blocks = [
  FamilyBlock.new({ "L1" => %w[nil cons] }, parameters: 1),
  FamilyBlock.new({ "L2" => %w[nil cons] }, parameters: 1),
  FamilyBlock.new({ "Row" => %w[nil cons] }, parameters: 1),
  FamilyBlock.new({ "Forest" => %w[leaf node] }, auxiliary: 1),
  FamilyBlock.new({ "EvenBag" => %w[nil push], "OddBag" => %w[push] }, parameters: 1),
  FamilyBlock.new({ "Grove" => %w[tip fork] }, auxiliary: 2),
  FamilyBlock.new({ "ExprTree" => %w[atom wrap], "BlockTree" => %w[seq] }, auxiliary: 1)
]
# Arbor は Child と Ignore の定義を登録してから検査する。
arbor = FamilyBlock.new({ "Arbor" => %w[leaf node label] })
exports = (blocks + [arbor]).flat_map(&:names)
commands.concat(exports.map { |name| "#eval dumpSignature `#{name}" })
signatures = %w[Quot Quot.mk Quot.lift Quot.ind Quot.sound Eq Eq.refl Eq.rec Nat.rec
                Subtype Subtype.mk Subtype.val Subtype.property List List.cons List.rec Bool.rec
                Array Array.mk Array.toList ByteArray ByteArray.mk ByteArray.data
                ByteArray.IsValidUTF8 ByteArray.IsValidUTF8.intro String String.ofByteArray
                String.isValidUTF8 String.toByteArray String.toUTF8 String.ofList List.utf8Encode
                UInt8 UInt8.ofBitVec UInt8.toBitVec UInt8.ofNat UInt8.toNat
                BitVec BitVec.ofFin BitVec.toFin BitVec.toNat BitVec.ofNat
                Fin Fin.val Char Char.val Char.ofNat Char.toNat
                outParam OfNat OfNat.mk OfNat.ofNat instOfNatNat Add Add.mk Add.add instAddNat
                HAdd HAdd.mk HAdd.hAdd instHAdd NatPow NatPow.mk NatPow.pow instNatPowNat
                Pow Pow.mk Pow.pow instPowNat HPow HPow.mk HPow.hPow instHPow]
commands << "#eval dumpProof `ex"
commands.concat(signatures.map { |name| "#eval dumpSignature `#{name}" })
parts = ["import Lean.CoreM", sources["inductive1"].split("universe u v").first,
         sources["etaFirst"], sources["proofIrrelFVar"],
         sources["kernel1"].lines.grep(/^def a[123] /),
         sources["kernel2"].lines.grep(/^def c[12] /),
         sources["eta"].lines.grep(/^def aux/),
         File.read("tools/Cases.lean", encoding: "UTF-8"),
         File.read("tools/Export.lean", encoding: "UTF-8"),
         File.read("tools/LetCases.lean", encoding: "UTF-8"),
         File.read("tools/CompareNat.lean", encoding: "UTF-8"), commands]
File.write("tmp/Run.lean", parts.join("\n"), encoding: "UTF-8")
out, status = Open3.capture2e("lean", "tmp/Run.lean")
abort out unless status.success?
rows = out.lines.grep(/^EXPORT /).map { |line| JSON.parse(line.delete_prefix("EXPORT ")) }
abort "unexpected declarations" unless rows.map(&:first) == names + %w[ex ex] + exports + ['ex'] + signatures

checker = MiniLean::Prelude.new
lets = out.lines.grep(/^LET /)
abort "missing let cases" unless lets.size == 16
lets.each do |line|
  label, term, expected = JSON.parse(line.delete_prefix("LET "))
  if label == "metadata"
    key = { "str" => { "pre" => "anonymous", "str" => "borrowed" } }
    data = [[key, { "ofBool" => { "v" => true } }]]
    tagged = ["mdata", data, checker.const("Nat")]
    other = ["mdata", [[key, { "ofBool" => { "v" => false } }]], checker.const("Nat")]
    structural = MiniLean::ComparisonCache.new.alpha_equal?(tagged, other)
    result = "METAEQ #{structural} #{checker.equal_terms?(tagged, other)}"
    abort "metadata comparison mismatch" unless out.lines.grep(/^METAEQ /).map(&:strip) == [result]
    puts result
    abort "metadata lost" unless term[1] == tagged && expected[1..2] == [tagged, tagged]
  end
  begin
    actual = checker.infer(term)
  rescue MiniLean::Error
    raise if expected
    actual = nil
  end
  abort "#{label}: Lean #{expected.inspect}, Ruby #{actual.inspect}" unless actual == expected
  puts "let #{label} #{actual ? 'accepted' : 'rejected'}"
end

comparisons = out.lines.grep(/^COMPARE /)
abort "missing Nat comparisons" unless comparisons.size == 25
comparisons.each do |line|
  label, left, right, expected = JSON.parse(line.delete_prefix("COMPARE "))
  checker.check(left, checker.infer(right))
  actual = checker.equal_terms?(left, right)
  abort "#{label}: Lean #{expected}, Ruby #{actual}" unless actual == expected
  puts "conversion #{label} #{actual}"
end
require_relative "signature"
rows.pop(signatures.size).each do |row|
  name, type, params = row
  signature = Signature.new(name, type, params)
  exact = MiniLean::Quotient::KINDS.key?(name) || name == "Quot.sound"
  signature.compare(checker, exact_binders: exact)
  puts "signature #{signature.name}"
end

Signature.new(*rows.pop).replay(checker)
puts "polymorphic ex"

types = rows.pop(exports.size).to_h do |name, type, params|
  [name, Signature.new(name, type, params)]
end
blocks.each { |block| block.compare(checker, types) }

rows.each_with_index do |(name, type, value, kind, hint), index|
  arbor.compare(checker, types) if name == "arborCompute"
  key = name == "ex" ? "ex#{index - names.size}" : name
  axiom = kind == "axiom"
  abort "unexpected axiom: #{name}" unless axiom == %w[p pAdd].include?(name)
  case kind
  when "axiom" then checker.declare(key, type)
  when "theorem" then checker.theorem(key, type, value)
  when "opaque" then checker.declare(key, type, value, opaque: true)
  when "definition"
    hint = hint.to_sym if hint.is_a?(String)
    checker.declare(key, type, value, hint: hint)
  else abort "unsupported declaration: #{name}"
  end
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

require_relative "parameter_probe"
ParameterProbe.compare

require_relative "safety_probe"
SafetyProbe.compare

require_relative "limit_probe"
LimitProbe.compare(sources.fetch("kernelMaxRecDepth"))

require_relative "nested_cost_probe"
NestedCostProbe.compare

require_relative "nested_names_probe"
NestedNamesProbe.compare

require_relative "diagnostic_probe"
DiagnosticProbe.compare

require_relative "whnf_cost_probe"
WhnfCostProbe.compare

require_relative "nat_size_probe"
require_relative "bare_nat_probe"
NatSizeProbe.compare
BareNatProbe.compare

require_relative "quotient_probe"
QuotientProbe.compare

require_relative "quot_import_probe"
QuotImportProbe.compare

require_relative "level_probe"
LevelProbe.compare

require_relative "codegen_name_probe"
CodegenNameProbe.compare

require_relative "import_graph_probe"
ImportGraphProbe.compare

require_relative "import_conflicts_probe"
ImportConflictsProbe.compare

require_relative "extension_probe"
ExtensionProbe.compare

require_relative "utf8_probe"
Utf8Probe.compare

require_relative "info_probe"
InfoProbe.compare

require_relative "def_eq_probe"
DefEqProbe.compare

require_relative "regular_probe"
RegularProbe.compare

require_relative "trusted_import_probe"
TrustedImportProbe.compare

require_relative "olean_probe"
OleanProbe.compare

require_relative "olean_origin_probe"
OleanOriginProbe.compare

require_relative "module_name_probe"
ModuleNameProbe.compare

require_relative "split_module_probe"
SplitModuleProbe.compare

require_relative "persistent_extension_probe"
PersistentExtensionProbe.compare
