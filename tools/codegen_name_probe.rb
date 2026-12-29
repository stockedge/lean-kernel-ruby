# frozen_string_literal: true

require "open3"
require "json"
require "fileutils"
require_relative "../lib/checker"

module CodegenNameProbe
  module_function

  def compare
    # import all で公式の非公開の判定関数をテストから参照する。
    imports = ["module", "import all Lean.Environment", "public import Lean.CoreM",
               "public meta import Lean.CoreM", "meta section"]
    parts = %w[Export CodegenNames].map { |name| File.read("tools/#{name}.lean", encoding: "UTF-8") }
    FileUtils.mkdir_p("tmp")
    script = "tmp/RunCodegenNames.lean"
    File.write(script, (imports + parts).join("\n"), encoding: "UTF-8")
    output, status = Open3.capture2e("lean", script)
    abort output unless status.success?
    rows = output.lines.grep(/^CODEGENNAME /).map { |line| JSON.parse(line.delete_prefix("CODEGENNAME ")) }
    abort "incomplete codegen names" unless rows.size == 21 && rows.map(&:first).uniq.size == 21

    kernel = MiniLean::Checker.new(module_names: %w[Declarations Generated])
    rows.each do |name, generated|
      kernel.declare(name, kernel.sort(1))
      kernel.record_module_origin(name, 0)
      kernel.record_extra_origin(name, 1)
      expected = generated ? "Generated" : "Declarations"
      abort "wrong module for #{name}" unless kernel.module_name_for(name) == expected
    end
    puts "CODEGENNAME #{rows.size} module lookups"
  end
end

CodegenNameProbe.compare if $PROGRAM_NAME == __FILE__
