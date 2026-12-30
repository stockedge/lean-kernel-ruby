# frozen_string_literal: true

require_relative "olean"

module QuotImportProbe
  extend MiniLean::Terms
  module_function

  def observe(env)
    # 型検査と弱頭簡約を別々に呼び出して、どちらが宣言表を必要とするか調べる。
    z = nat(0)
    mk = app(const("Quot.mk"), z, z, nat(7))
    term = app(const("Quot.lift"), z, z, z, lam(sort(0), var(0)), z, mk)
    result = env.kernel_whnf(term)
    reduced = result == term ? "stuck" : result
    reduced = "seven" if result == nat(7)
    checked = begin
      env.kernel_check(term)
      true
    rescue MiniLean::Error => error
      raise unless error.kind == :unknownConstant
      false
    end
    added = begin
      child = env.add_decl_core(:quotient)
      child.contains_constant?("Quot") ? "declared" : "unchanged"
    rescue MiniLean::Error => error
      raise unless error.kind == :unknownConstant
      error.details.fetch(:name)
    end
    [env.quotient_initialized?, env.contains_constant?("Quot"), added, reduced, checked]
  end

  def compare
    Dir.mktmpdir do |dir|
      # prelude のみ。依存先も宣言もないモジュールで import 自体の効果を測る。
      File.write(File.join(dir, "Bare.lean"), "prelude\n")
      out, status = Open3.capture2e("lean", "-o", "Bare.olean", "Bare.lean", chdir: dir)
      raise out unless status.success?
      script = File.join(__dir__, "QuotImport.lean")
      out, status = Open3.capture2e({ "LEAN_PATH" => dir }, "lean", "--run", script)
      raise out unless status.success?
      expected = out.lines.map { |line| JSON.parse(line) }
      raise "missing official results" unless expected.size == 2
      empty = MiniLean::Olean.import_modules([])
      bare = MiniLean::Olean.import_modules(["Bare"], search_paths: [dir])
      file = MiniLean::Olean.read(File.join(dir, "Bare.olean"))
      actual = [observe(empty), observe(bare), observe(file)]
      raise "quotient import mismatch #{actual} vs #{expected}" unless actual == [*expected, expected.last]
      puts "QUOTIMPORT #{actual.inspect}"
    end
  end
end

QuotImportProbe.compare if $PROGRAM_NAME == __FILE__
