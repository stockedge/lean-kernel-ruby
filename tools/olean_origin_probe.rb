# frozen_string_literal: true

require_relative "olean"

# コンパイラが実際に生成した名前を、独立した Lean プロセスから照会する。
module OleanOriginProbe
  module_function

  def lean(dir, *args)
    out, status = Open3.capture2e({ "LEAN_PATH" => dir }, "lean", *args, chdir: dir)
    raise out unless status.success?
    out
  end

  def prepare(dir)
    body = <<~LEAN
      inductive Token where
        | yes
        | no
      def choose (x _y : Token) : Token := x
    LEAN
    File.write(File.join(dir, "Base.lean"), "prelude\naxiom Marker : Type\n")
    lean(dir, "-o", "Base.olean", "Base.lean")
    headers = { "PlainTokens" => "prelude\nimport Base\n", "Tokens" => "module\nprelude\npublic section\n" }
    headers.each do |name, header|
      File.write(File.join(dir, "#{name}.lean"), header + body)
      lean(dir, "-o", "#{name}.olean", "#{name}.lean")
    end
    File.write(File.join(dir, "Lookup.lean"), <<~LEAN)
      import Lean.CoreM
      open Lean
      def main : IO Unit := do
        initSearchPath (← findSysroot)
        for (name, view) in [(`PlainTokens, OLeanLevel.private), (`Tokens, .exported),
            (`Tokens, .server), (`Tokens, .private)] do
          let env ← importModules #[{module := name}] {} (level := view)
          for n in [`choose, `choose._boxed, `choose._redArg, `choose._redArg._boxed, `absent] do
            let idx := env.toKernelEnv.getModuleIdxFor? n
            let origin := idx.map fun i => env.header.moduleNames[i.toNat]!.toString
            IO.println (Json.arr #[toJson n.toString, toJson origin, toJson (env.toKernelEnv.find? n).isSome]).compress
    LEAN
    lean(dir, "--run", "Lookup.lean").lines.map { |line| JSON.parse(line) }
  end

  def compare
    Dir.mktmpdir do |dir|
      rows = prepare(dir)
      views = [["PlainTokens", :private], ["Tokens", :exported], ["Tokens", :server], ["Tokens", :private]]
      raise "incomplete origin probe" unless rows.size == views.size * 5
      raise "missing generated name" unless rows.include?(["choose._redArg", "Tokens", false])
      views.each do |name, view|
        expected = rows.shift(5)
        file = MiniLean::Olean.read(File.join(dir, "#{name}.olean"), view: view)
        imported = MiniLean::Olean.import_modules([name], view: view, search_paths: [dir])
        [file, imported].each do |env|
          expected.each do |key, origin, declared|
            actual = [env.module_name_for(key), env.contains_constant?(key)]
            raise "#{name} #{view} #{key}: #{actual.inspect}" unless actual == [origin, declared]
          end
        end
      end
      # シグネチャだけが残った場合、内部用の表を公開用で代用しない。
      File.rename(File.join(dir, "Tokens.ir"), File.join(dir, "Tokens.ir.saved"))
      begin
        MiniLean::Olean.read(File.join(dir, "Tokens.olean"))
        raise "incomplete IR accepted"
      rescue MiniLean::Error => error
        raise unless error.message.include?("Tokens.ir")
      end
      puts "OLEAN 40 origin and membership checks, incomplete IR rejected"
    end
  end
end

OleanOriginProbe.compare if $PROGRAM_NAME == __FILE__
