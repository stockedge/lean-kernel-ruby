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

  # 非公開の import all と公開の meta import を同じファイルに保存する。
  def check_import_edges(dir)
    compile(dir, "Side", "module\nprelude\npublic axiom SideType : Type\n")
    compile(dir, "Reference", <<~LEAN)
      module
      prelude
      import all Parts
      public meta import Side
      #check secretX
    LEAN
    roots = [["Parts", false, true, false], ["Side", true, false, true]]
    reference = MiniLean::Olean.read(File.join(dir, "Reference.olean"), view: :exported)
    raise "unexpected Lean imports" unless reference.module_imports.fetch("Reference") == roots
    base = MiniLean::Olean.import_modules(roots, view: :exported, search_paths: [dir])
    raise "lost private import" unless base.contains_constant?("secretX")
    raise "private import leaked" if base.find_exported_constant("ExternalA")
    raise "missing reexport" unless base.find_exported_constant("SideType")
    base.declare("localCopy", const("ExternalA"), const("secretX"))
    path = File.join(dir, "Facade.olean")
    MiniLean::Olean.write(base, path, module_name: "Facade", imports: roots, exports: {})
    exposed = MiniLean::Olean.read(path, view: :exported)
    raise "import flags changed" unless exposed.module_imports.fetch("Facade") == roots
    raise "wrong public names" unless exposed.constant_names == reference.constant_names
    raise "missing public import" unless exposed.constant_names == ["SideType"]
    internal = MiniLean::Olean.read(path)
    raise "missing body" unless internal.kernel_whnf(const("localCopy")) == const("secretX")
    raise "private dependency exposed" if internal.find_exported_constant("ExternalA")
    compile(dir, "Consumer", "module\nprelude\nimport Facade\n#check SideType\n")
    compile(dir, "NoSecret", "module\nprelude\nimport Facade\n#check secretX\n", expect_error: true)
    compile(dir, "AllConsumer", "module\nprelude\nimport all Facade\n#check secretX\n#check localCopy\n")
    begin
      MiniLean::Olean.write(base, path, module_name: "Facade", imports: roots, exports: { "localCopy" => :full })
      raise "private import accepted as public"
    rescue MiniLean::Error => error
      raise unless error.message.include?("kernel rejected")
    end
    puts "IMPORTFLAGS private all, public meta, transitive visibility checked"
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
      check_import_edges(dir)
    end
  end
end

SplitModuleProbe.compare if $PROGRAM_NAME == __FILE__
