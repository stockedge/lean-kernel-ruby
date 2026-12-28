# frozen_string_literal: true

require "digest"
require "json"
require "open3"
require "fileutils"
require_relative "../lib/prelude"

REV = "6be762c4573d467cf3159beda61a8e74cc269a36"
FILES = {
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
commands = names.map { |name| "#eval dumpDecl `#{name} 0" }
commands += ["#eval dumpDecl `ex 0", "#eval dumpDecl `ex 1"]
parts = ["import Lean.CoreM", sources["etaFirst"], sources["proofIrrelFVar"],
         sources["kernel1"].lines.grep(/^def a[123] /),
         sources["kernel2"].lines.grep(/^def c[12] /),
         sources["eta"].lines.grep(/^def aux/),
         File.read("tools/Export.lean", encoding: "UTF-8"), commands]
File.write("tmp/Run.lean", parts.join("\n"), encoding: "UTF-8")
out, status = Open3.capture2e("lean", "tmp/Run.lean")
abort out unless status.success?
rows = out.lines.grep(/^EXPORT /).map { |line| JSON.parse(line.delete_prefix("EXPORT ")) }
abort "unexpected declarations" unless rows.map(&:first) == names + %w[ex ex]

checker = MiniLean::Prelude.new
rows.each_with_index do |(name, type, value), index|
  key = name == "ex" ? "ex#{index - names.size}" : name
  axiom = %w[p pAdd].include?(name)
  checker.declare(key, translate(type), axiom ? nil : translate(value))
  puts "#{axiom ? 'assumed' : 'checked'} #{key}"
end

checks = sources.values.join("\n").scan(/info: (a1|c1) =\?= (\w+) := (true|false)/)
abort "missing comparisons" unless checks.size == 3
checks.each do |a, b, expected|
  actual = checker.equal_terms?(checker.const(a), checker.const(b))
  abort "mismatch #{a} #{b}" unless actual.to_s == expected
  puts "#{a} =?= #{b} -> #{actual}"
end
