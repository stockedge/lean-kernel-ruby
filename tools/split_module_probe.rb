# frozen_string_literal: true

require_relative "olean"

# 同じ例を Lean と Ruby から一つずつ書き出し、三段階の見え方を照合する。
module SplitModuleProbe
  extend MiniLean::Terms
  module_function

  def compile(dir, name, source, expect_error: false)
    File.write(File.join(dir, "#{name}.lean"), source)
    output, status = Open3.capture2e({ "LEAN_PATH" => dir }, "lean", "-o", "#{name}.olean",
                                    "#{name}.lean", chdir: dir)
    if expect_error
      raise "private name exposed: #{output}" if status.success? || !output.include?("Unknown identifier `secretX`")
    else
      raise output unless status.success?
    end
  end

  def example
    checker = MiniLean::Checker.new
    type = checker.declare("ExternalA", sort(1))
    value = checker.declare("secretX", type)
    checker.declare("copyX", type, value)
    checker
  end

  def check_views(path)
    %i[exported server private].each do |view|
      env = MiniLean::Olean.read(path, view: view)
      secret = env.constant_names.find { |name| name.end_with?("secretX") }
      kind = env.constant_info("copyX").kind
      value = env.kernel_whnf(const("copyX"))
      raise "wrong exported signature" unless env.find_exported_constant("copyX").kind == :axiom
      if view == :private
        raise "missing private value" unless secret && kind == :definition && value == const(secret)
        raise "private declaration leaked" if env.find_exported_constant(secret)
      else
        raise "unexpected body" unless !secret && kind == :axiom && value == const("copyX")
      end
      puts "SPLIT #{File.basename(path)} #{view} #{kind} #{env.constant_names.size}"
    end
  end

  def compare
    Dir.mktmpdir("split-") do |dir|
      compile(dir, "Official", <<~LEAN)
        module
        prelude
        public axiom ExternalA : Type
        axiom secretX : ExternalA
        public noncomputable def copyX : ExternalA := secretX
      LEAN
      check_views(File.join(dir, "Official.olean"))

      path = File.join(dir, "Parts.olean")
      exports = { "ExternalA" => :full, "copyX" => :axiom }
      MiniLean::Olean.write(example, path, module_name: "Parts", exports: exports)
      check_views(path)
      imported = MiniLean::Olean.import_modules(["Parts"], search_paths: [dir])
      raise "wrong internal definition" unless imported.constant_info("copyX").kind == :definition
      raise "lost public signature" unless imported.find_exported_constant("copyX").kind == :axiom
      raise "import exposed private name" if imported.find_exported_constant("secretX")
      compile(dir, "Visible", "module\nprelude\nimport Parts\n#check copyX\n")
      compile(dir, "Hidden", "module\nprelude\nimport Parts\n#check secretX\n", expect_error: true)
      compile(dir, "Internal", "module\nprelude\nimport all Parts\n#check secretX\n")

      # 公開側だけで本体を再検査できない。既存の三ファイルは変更しない。
      files = [path, "#{path}.server", "#{path}.private"]
      before = files.map { |file| File.binread(file) }
      begin
        MiniLean::Olean.write(example, path, module_name: "Parts", exports: exports.merge("copyX" => :full))
        raise "hidden dependency accepted"
      rescue MiniLean::Error => error
        raise unless error.message.include?("kernel rejected")
      end
      raise "changed previous module" unless files.map { |file| File.binread(file) } == before
      puts "SPLIT checked import, import all and rejected hidden dependency"
    end
  end
end

SplitModuleProbe.compare if $PROGRAM_NAME == __FILE__
