# frozen_string_literal: true

require_relative "olean"
require "open3"
require "fileutils"

module PersistentExtensionProbe
  module_function

  # Ruby の復元処理を通さず、公式の拡張 API だけで公開記録を取り出す。
  def native_rows(dir, level: :exported)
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
        let env ← importModules #[{module := `Notes}] {} (level := .#{level}) (loadExts := true)
        let parent := wordCounter.addEntry env "lean"
        let parts := wordCounter.exportEntriesFn parent (wordCounter.getState parent)
        let inherited ← wordCounter.addImportedFn #[parts.private] { env, opts := {} }
        let child := wordCounter.addEntry (wordCounter.setState env inherited) "ruby"
        let (total, n) := wordCounter.getState child
        IO.println (toJson #[parts.exported, parts.server, parts.private, #[total, n]]).compress
        let idx := (env.getModuleIdx? `Notes).get!
        for (label, level) in #[("exported", OLeanLevel.exported),
                                ("server", OLeanLevel.server), ("private", OLeanLevel.private)] do
          IO.println (toJson (label, rubyEntries.getModuleEntries env idx level)).compress
        let rows := rubyEntries.getModuleIREntries env (env.getModuleIdx? `Notes).get!
        IO.println (toJson rows).compress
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
      native = native_rows(dir, level: :server)
      public_rows, server_rows, private_rows, child_state = native.shift
      native_by_level = native.shift(3).to_h do |label, lines|
        [label.to_sym, lines.map { |line| JSON.parse(line) }]
      end
      expected_by_level = native_by_level.transform_values do |rows|
        rows.filter_map { |row| row[2] if row[0] == "Demo" }
      end
      ir_rows = native.shift.map { |line| JSON.parse(line) }
      ir_values = ir_rows.filter_map { |row| row[2] if row[0] == "Demo" }
      raise "native extension mismatch" unless native == [["Demo", "exported", values.first]]
      raise "unexpected API level mapping" unless expected_by_level == {
        exported: values.take(1), server: values.take(2), private: values.take(2)
      }
      raise "unexpected server environment IR entries" unless ir_values == values.take(1)

      reader = MiniLean::PersistentEnvExtension.new("Demo")
      levels.each_with_index do |level, i|
        env = MiniLean::Olean.read(path, view: level, extensions: [reader, count])
        expected = [public_rows, server_rows, private_rows].fetch(i)
        raise "counter export" unless count.get_module_entries(env, "Notes", level: :selected) == expected
        raise "counter import" unless count.get_state(env) == { total: expected.sum, local: 0 }
        unless reader.get_module_entries(env, "Notes", level: :selected) == values.take(i + 1)
          raise "unexpected selected #{level} entries"
        end
        expected_default = level == :private ? values : values.take(1)
        unless reader.get_module_entries(env, "Notes") == expected_default
          raise "unexpected default exported entries at #{level}"
        end
        expected_ir_values = level == :private ? values : values.take(1)
        unless reader.get_module_ir_entries(env, "Notes") == expected_ir_values
          raise "unexpected #{level} IR entries"
        end
        current_level_entries = case level
                                when :exported then { exported: values.take(1), server: values.take(1), private: values.take(1) }
                                when :server then expected_by_level
                                when :private then { exported: values, server: values, private: values }
                                end
        %i[exported server private].each do |entry_level|
          expected_level = current_level_entries.fetch(entry_level)
          unless reader.get_module_entries(env, "Notes", level: entry_level) == expected_level
            raise "unexpected #{level} environment at #{entry_level}"
          end
        end
      end
      child = reader.add_entry(env, "child")
      child = count.add_entry(child, "ruby")
      raise "native counter state" unless count.get_state(child).values_at(:total, :local) == child_state
      target = MiniLean::Olean.write(child, File.join(dir, "Child.olean"), module_name: "Child", imports: ["Notes"])
      loaded = MiniLean::Olean.read(target, extensions: [reader, count])
      raise "counter sum" unless count.get_state(loaded) == { total: 8, local: 0 }
      raise "duplicate imports" unless reader.entries(loaded) == values + ["child"]
      raise "unexpected source" unless reader.get_module_entries(loaded, "Child") == ["child"]
      raise "unexpected child IR source" unless reader.get_module_ir_entries(loaded, "Child") == ["child"]
      raise "unexpected parent IR source" unless reader.get_module_ir_entries(loaded, "Notes") == values
      puts "Persistent extension: Lean API, three views, IR entries and child import passed"
    end
  end
end
