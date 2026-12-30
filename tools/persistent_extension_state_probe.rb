# frozen_string_literal: true

require "json"
require "open3"
require "tmpdir"
require "fileutils"
require_relative "olean"

module PersistentExtensionStateProbe
  module_function

  def compare
    lean_output = nil
    Dir.mktmpdir("persistent-extension-state-") do |dir|
      %w[PersistentExtensionState.lean PersistentExtensionStateMain.lean].each do |file|
        FileUtils.cp(File.join(__dir__, file), dir)
      end
      env = { "LEAN_PATH" => dir }
      output, status = Open3.capture2e(env, "lean", "-o", "PersistentExtensionState.olean",
                                       "PersistentExtensionState.lean", chdir: dir)
      raise output unless status.success?
      lean_output, status = Open3.capture2e(env, "lean", "--run", "PersistentExtensionStateMain.lean",
                                            chdir: dir)
      raise lean_output unless status.success?
    end

    native = JSON.parse(lean_output.lines.last)
    extension = MiniLean::CustomPersistentExtension.new("MiniLean.PersistentStateProbeV1",
      initial_factory: -> { { total: 0, local: [] } },
      add_imported: ->(modules) { { total: modules.flatten.sum, local: [] } },
      add_entry: ->(state, value) {
        { total: state.fetch(:total) + value, local: state.fetch(:local) + [value] }
      },
      export_entries: ->(_env, state) {
        total = state.fetch(:total)
        local = state.fetch(:local)
        { exported: [total], server: [total], private: local }
      })
    env = extension.restore(MiniLean::Checker.new(extensions: [extension]),
                            { "SyntheticParent" => [["MiniLean.PersistentStateProbeV1", "private", 3],
                                                     ["MiniLean.PersistentStateProbeV1", "private", 5]] })
    imported = extension.get_state(env)
    changed = extension.add_entry(env, 7)
    total, local = extension.get_state(changed).values_at(:total, :local)
    exported = extension.export_entries(changed, include_imports: false)
    ruby = [imported.fetch(:total), imported.fetch(:local).size, total, local.size,
            exported.fetch(:exported).size, exported.fetch(:exported).first&.last,
            exported.fetch(:server).size, exported.fetch(:server).first&.last,
            exported.fetch(:private).size, exported.fetch(:private).first&.last]
    raise "official persistent extension state mismatch: Lean #{native.inspect}, Ruby #{ruby.inspect}" unless native == ruby

    puts "Persistent extension state: Lean and Ruby matched #{native.inspect}"
    native
  end
end

PersistentExtensionStateProbe.compare if $PROGRAM_NAME == __FILE__
