# frozen_string_literal: true

require_relative "olean"

# 公式のコンパイラと Ruby の間を往復し、成分の境界と所属先を確かめる。
module ModuleNameProbe
  module_function

  def compile(dir, source, body)
    File.write(File.join(dir, "#{source}.lean"), body, encoding: "UTF-8")
    out, status = Open3.capture2e({ "LEAN_PATH" => dir }, "lean", "-o", "#{source}.olean",
                                 "#{source}.lean", chdir: dir)
    raise out unless status.success?
  end

  def compare
    Dir.mktmpdir do |dir|
      FileUtils.mkdir_p(File.join(dir, "教材"))
      compile(dir, "教材/第1.章", "module\nprelude\npublic axiom ExampleA : Type\n")
      parent = "«教材».«第1.章»"
      direct = MiniLean::Olean.read(File.join(dir, "教材", "第1.章.olean"),
                                   module_name: parent, search_paths: [dir])
      raise "wrong direct module" unless direct.module_names.last == parent
      raise "wrong direct declaration" unless direct.module_name_for("ExampleA") == parent
      base = MiniLean::Olean.import_modules(["教材.«第1.章»"], search_paths: [dir])
      raise "wrong parent" unless base.module_name_for("ExampleA") == parent

      base.declare("ExampleX", base.const("ExampleA"))
      target = File.join(dir, "007.olean")
      MiniLean::Olean.write(base, target, module_name: "007", imports: [parent], exports: { "ExampleX" => :full })
      numeric = MiniLean::Olean.read(target, module_name: "007", search_paths: [dir])
      raise "lost leading zero in direct read" unless numeric.module_names.last == "«007»"
      raise "wrong direct numeric declaration" unless numeric.module_name_for("ExampleX") == "«007»"
      compile(dir, "Consumer", <<~LEAN)
        module
        prelude
        public import «007»
        public noncomputable def copyX : ExampleA := ExampleX
      LEAN
      direct = MiniLean::Olean.read(target)
      consumer = MiniLean::Olean.read(File.join(dir, "Consumer.olean"))
      [direct, consumer].each do |env|
        raise "wrong numeric component" unless env.module_name_for("ExampleX") == "«007»"
        raise "wrong dependency" unless env.module_imports.fetch("«007»").first.first == parent
        raise "lost public name" unless env.find_exported_constant("ExampleX")
      end
      raise "lost body" unless consumer.kernel_whnf(consumer.const("copyX")) == consumer.const("ExampleX")
      puts "MODULE NAMES #{consumer.module_names.join(' -> ')}"
    end
  end
end

ModuleNameProbe.compare if $PROGRAM_NAME == __FILE__
