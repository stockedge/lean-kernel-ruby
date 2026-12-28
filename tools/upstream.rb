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
examples = %w[liftZero._proof_1 liftZero liftZero_mk quotientCases projectValue project_mk greeting subtypeEta etaIndexK utf8Bytes byteWrap scalarTea scalarOverflow scalarSurrogate]
names.concat(examples)
commands = names.map { |name| "#eval dumpDecl `#{name} 0" }
commands += ["#eval dumpDecl `ex 0", "#eval dumpDecl `ex 1"]
families = %w[L1 L2]
exports = families.flat_map { |f| [f, "#{f}.nil", "#{f}.cons", "#{f}.rec"] }
commands.concat(exports.map { |name| "#eval dumpDecl `#{name} 0" })
signatures = %w[Quot Quot.mk Quot.lift Quot.ind Quot.sound Eq Eq.refl Eq.rec Nat.rec
                Subtype Subtype.mk Subtype.val Subtype.property List List.cons List.rec Bool.rec]
commands.concat(signatures.map { |name| "#eval dumpDecl `#{name} 1" })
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
abort "unexpected declarations" unless rows.map(&:first) == names + %w[ex ex] + exports + signatures

checker = MiniLean::Prelude.new
# 同じ定数について Lean の型と Ruby が推論した型を比較する。
rows.pop(signatures.size).each do |name, type, _|
  count = case name
          when "Quot.lift", "Eq.rec", "List.rec" then 2
          else 1
          end
  checker.check(checker.const(name, *Array.new(count, 1)), translate(type))
  puts "signature #{name}"
end

# L1 と L2 は u = 0 で固定し、型名から具体化済みのレベルを取り除く。
def specialize(tree, names)
  return tree unless tree.is_a?(Array)
  return ["const", tree[1], []] if tree.first == "const" && names.include?(tree[1]) && tree.last == [0]
  tree.map { |item| specialize(item, names) }
end

declarations = rows.pop(exports.size).to_h { |name, type, _| [name, specialize(translate(type), exports)] }
families.each do |family|
  ctors = %w[nil cons].to_h do |suffix|
    name = "#{family}.#{suffix}"
    [name, declarations.fetch(name)]
  end
  checker.inductive({ family => [declarations.fetch(family), ctors] }, parameters: 1)
  rec = "#{family}.rec"
  checker.check(checker.const(rec, 0), declarations.fetch(rec))
  puts "matched #{rec}"
end

rows.each_with_index do |(name, type, value), index|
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
