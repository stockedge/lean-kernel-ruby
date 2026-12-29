# frozen_string_literal: true

require_relative "olean"
require "open3"
require "fileutils"

module PersistentExtensionProbe
  module_function

  # Ruby の復元処理を通さず、公式の拡張 API だけで公開記録を取り出す。
  def native_rows(dir)
    FileUtils.cp(File.join(__dir__, "RubyEntries.lean"), dir)
    File.write(File.join(dir, "Check.lean"), <<~LEAN)
      import RubyEntries
      open Lean
      unsafe def main : IO Unit := do
        initSearchPath (← findSysroot)
        enableInitializersExecution
        let env ← importModules #[{module := `Notes}] {} (level := .exported) (loadExts := true)
        for row in rubyEntries.getModuleEntries env (env.getModuleIdx? `Notes).get! do
          IO.println row
    LEAN
    run = lambda do |*args|
      out, status = Open3.capture2e({ "LEAN_PATH" => dir }, "lean", *args, chdir: dir)
      raise out unless status.success?
      out
    end
    run.call("-o", "RubyEntries.olean", "RubyEntries.lean")
    run.call("--run", "Check.lean").lines.map { |line| JSON.parse(line) }
  end

  def compare
    Dir.mktmpdir do |dir|
      ext = MiniLean::PersistentEnvExtension.new("Demo")
      env = MiniLean::Checker.new(extensions: [ext])
      levels = %i[exported server private]
      values = levels.map { |level| { "key" => level.to_s } }
      levels.zip(values).each { |level, value| env = ext.add_entry(env, value, visibility: level) }
      path = MiniLean::Olean.write(env, File.join(dir, "Notes.olean"), module_name: "Notes", exports: {})
      raise "native extension mismatch" unless native_rows(dir) == [["Demo", "exported", values.first]]

      reader = MiniLean::PersistentEnvExtension.new("Demo")
      levels.each_with_index do |level, i|
        env = MiniLean::Olean.read(path, view: level, extensions: [reader])
        raise "unexpected #{level} entries" unless reader.get_module_entries(env, "Notes") == values.take(i + 1)
      end
      child = reader.add_entry(env, "child")
      target = MiniLean::Olean.write(child, File.join(dir, "Child.olean"), module_name: "Child", imports: ["Notes"])
      loaded = MiniLean::Olean.read(target, extensions: [reader])
      raise "duplicate imports" unless reader.entries(loaded) == values + ["child"]
      raise "unexpected source" unless reader.get_module_entries(loaded, "Child") == ["child"]
      puts "Persistent extension: Lean API, three views and child import passed"
    end
  end
end
