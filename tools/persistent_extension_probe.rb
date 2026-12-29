# frozen_string_literal: true

require_relative "olean"
require "open3"
require "fileutils"

module PersistentExtensionProbe
  module_function

  # Ruby の復元処理を通さず、公式の拡張 API だけで公開記録を取り出す。
  def native_rows(dir)
    FileUtils.cp(File.join(__dir__, "RubyEntries.lean"), dir)
    File.open(File.join(dir, "RubyEntries.lean"), "a") do |file|
      file.puts <<~LEAN

        initialize wordCounter : PersistentEnvExtension Nat String (Nat × Nat) ←
          registerPersistentEnvExtension {
            name := `Demo.WordCounter
            mkInitial := pure (0, 0)
            addImportedFn := fun modules => pure (modules.flatten.foldl Nat.add 0, 0)
            addEntryFn := fun (total, n) word => (total + word.length, n + word.length)
            exportEntriesFnEx := fun _ (_, n) => ⟨#[], #[n], #[n, 0]⟩
          }
      LEAN
    end
    File.write(File.join(dir, "Check.lean"), <<~LEAN)
      import RubyEntries
      open Lean
      unsafe def main : IO Unit := do
        initSearchPath (← findSysroot)
        enableInitializersExecution
        let env ← importModules #[{module := `Notes}] {} (level := .exported) (loadExts := true)
        let parent := wordCounter.addEntry env "lean"
        let parts := wordCounter.exportEntriesFn parent (wordCounter.getState parent)
        let inherited ← wordCounter.addImportedFn #[parts.private] { env, opts := {} }
        let child := wordCounter.addEntry (wordCounter.setState env inherited) "ruby"
        let (total, n) := wordCounter.getState child
        IO.println (toJson #[parts.exported, parts.server, parts.private, #[total, n]]).compress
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

  def counter
    MiniLean::CustomPersistentExtension.new("Counter",
      initial: { total: 0, local: 0 },
      add_imported: ->(modules) { { total: modules.flatten.sum, local: 0 } },
      add_entry: ->(s, word) { { total: s[:total] + word.size, local: s[:local] + word.size } },
      export_entries: lambda do |_env, s|
        n = s[:local]
        { exported: [], server: [n], private: [n, 0] }
      end)
  end

  def compare
    Dir.mktmpdir do |dir|
      ext = MiniLean::PersistentEnvExtension.new("Demo")
      count = counter
      env = MiniLean::Checker.new(extensions: [ext, count])
      env = count.add_entry(env, "lean")
      levels = %i[exported server private]
      values = levels.map { |level| { "key" => level.to_s } }
      levels.zip(values).each { |level, value| env = ext.add_entry(env, value, visibility: level) }
      path = MiniLean::Olean.write(env, File.join(dir, "Notes.olean"), module_name: "Notes", exports: {})
      native = native_rows(dir)
      public_rows, server_rows, private_rows, child_state = native.shift
      raise "native extension mismatch" unless native == [["Demo", "exported", values.first]]

      reader = MiniLean::PersistentEnvExtension.new("Demo")
      levels.each_with_index do |level, i|
        env = MiniLean::Olean.read(path, view: level, extensions: [reader, count])
        expected = [public_rows, server_rows, private_rows].fetch(i)
        raise "counter export" unless count.get_module_entries(env, "Notes") == expected
        raise "counter import" unless count.get_state(env) == { total: expected.sum, local: 0 }
        raise "unexpected #{level} entries" unless reader.get_module_entries(env, "Notes") == values.take(i + 1)
      end
      child = reader.add_entry(env, "child")
      child = count.add_entry(child, "ruby")
      raise "native counter state" unless count.get_state(child).values_at(:total, :local) == child_state
      target = MiniLean::Olean.write(child, File.join(dir, "Child.olean"), module_name: "Child", imports: ["Notes"])
      loaded = MiniLean::Olean.read(target, extensions: [reader, count])
      raise "counter sum" unless count.get_state(loaded) == { total: 8, local: 0 }
      raise "duplicate imports" unless reader.entries(loaded) == values + ["child"]
      raise "unexpected source" unless reader.get_module_entries(loaded, "Child") == ["child"]
      puts "Persistent extension: Lean API, three views and child import passed"
    end
  end
end
