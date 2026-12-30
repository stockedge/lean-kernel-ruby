# frozen_string_literal: true

require_relative "olean"

module OleanProbe
  extend MiniLean::Terms
  module_function

  def example
    k = MiniLean::Checker.new
    a = k.declare("Sample.A", sort(1))
    x = k.declare("Sample.x", a)
    k.declare("Sample.«x.y»", a, x)
    k.declare("Sample.3", a, x)
    k.declare("Sample.«3»", a, x)
    k.polymorphic("Sample.hidden", [], a, x, opaque: true)
    k.polymorphic("Sample.id", [:u], pi(sort(:u), pi(var(0), var(1)), name: "α", info: :implicit),
                  lam(sort(:u), lam(var(0), var(0)), name: "α", info: :implicit), hint: :abbrev)
    k.declare("Sample.result", a, bind(a, x, app(const("Sample.id", 1), a, var(0)), name: "z"))
    eq = const("Eq", :u)
    family = pi(sort(:u), pi(var(0), pi(var(1), sort(0))))
    refl = pi(sort(:u), pi(var(0), app(eq, var(1), var(0), var(0))))
    k.inductive({ "Eq" => [family, { "Eq.refl" => refl }] }, parameters: 2, levels: [:u])
    k.install_quotient(include_sound: false)
    k.theorem("Sample.same", app(const("Eq", 1), a, x, x), app(const("Eq.refl", 1), a, x))
    box = const("Sample.Box")
    k.inductive({ "Sample.Box" => [sort(1), { "Sample.Box.mk" => pi(a, box) }] })
    k.declare("Sample.field", a, proj("Sample.Box", 0, app(const("Sample.Box.mk"), x)))
    group = %w[Sample.left Sample.right]
    k.mutual({ group.first => [a, const(group.last), 0, group],
               group.last => [a, const(group.first), 0, group] }, safety: :unsafe)
    k
  end

  def read_official(dir)
    File.write(File.join(dir, "External.lean"), <<~LEAN)
      prelude
      axiom ExternalA : Type
      axiom ExternalX : ExternalA
      noncomputable def externalCopy : ExternalA := ExternalX
    LEAN
    output, status = Open3.capture2e("lean", "-o", "External.olean", "External.lean", chdir: dir)
    raise output unless status.success?
    restored = MiniLean::Olean.read(File.join(dir, "External.olean"))
    raise "missing official declaration" unless restored.constant_names.size == 3
    raise "lost definition" unless restored.kernel_whnf(const("externalCopy")) == const("ExternalX")
    puts "OLEAN external definition reduced in Ruby"
    restored.declare("derived", const("ExternalA"), const("externalCopy"))
    MiniLean::Olean.write(restored, File.join(dir, "Derived.olean"), module_name: "Derived", imports: ["External"])
    File.write(File.join(dir, "Final.lean"), <<~LEAN)
      prelude
      import Derived
      noncomputable def finalCopy : ExternalA := derived
    LEAN
    output, status = Open3.capture2e({ "LEAN_PATH" => dir }, "lean", "-o", "Final.olean", "Final.lean", chdir: dir)
    raise output unless status.success?
    result = MiniLean::Olean.read(File.join(dir, "Final.olean"))
    raise "wrong order: #{result.module_names}" unless result.module_names == %w[External Derived Final]
    raise "missing imported declarations" unless result.constant_names.size == 5
    raise "lost imported definition" unless result.kernel_whnf(const("finalCopy")) == const("ExternalX")
    %w[ExternalX derived finalCopy].zip(result.module_names).each do |name, origin|
      raise "wrong origin: #{name}" unless result.module_name_for(name) == origin
    end
    puts "OLEAN transitive #{result.module_names.join(' ')}"
    diamond(dir)
  end

  def diamond(dir)
    # 同じ External を別々の枝から参照する。新しい枝は別のディレクトリに置く。
    Dir.mktmpdir("branch-") do |branch|
      side = MiniLean::Olean.import_modules(["External"], search_paths: [dir])
      side.declare("sideCopy", const("ExternalA"), const("ExternalX"))
      MiniLean::Olean.write(side, File.join(branch, "Side.olean"), module_name: "Side",
                            imports: ["External"], search_paths: [dir])
      roots = %w[Derived Side]
      joined = MiniLean::Olean.import_modules(roots, search_paths: [dir, branch])
      raise "duplicate dependency" unless joined.module_names == %w[External Derived Side]
      raise "different values" unless joined.kernel_is_def_eq?(const("derived"), const("sideCopy"))
      joined.declare("topCopy", const("ExternalA"), const("sideCopy"))
      path = File.join(dir, "Top.olean")
      MiniLean::Olean.write(joined, path, module_name: "Top", imports: roots, search_paths: [branch])
      top = MiniLean::Olean.read(path, search_paths: [branch])
      raise "wrong diamond" unless top.module_names == %w[External Derived Side Top]
      raise "wrong origin" unless top.module_name_for("sideCopy") == "Side"
      raise "wrong result" unless top.kernel_whnf(const("topCopy")) == const("ExternalX")
      begin
        MiniLean::Olean.write(joined, path, module_name: "Top", imports: ["Side"], search_paths: [branch])
        raise "lost a dependency"
      rescue MiniLean::Error => error
        raise unless error.message.include?("missing module in import closure: Derived")
      end
      puts "OLEAN diamond #{top.module_names.join(' ')}"
    end
  end

  def standard_library(dir)
    roots = ["Init.Prelude"]
    base = MiniLean::Olean.import_modules(roots)
    raise "wrong Nat origin" unless base.module_name_for("Nat") == roots.first
    child = base.add_decl_core(:definition, name: "sumFromRuby", type: const("Nat"),
                               value: app(const("Nat.add"), nat(10), nat(12)))
    path = File.join(dir, "Arithmetic.olean")
    MiniLean::Olean.write(child, path, module_name: "Arithmetic", imports: roots)
    File.write(File.join(dir, "CheckArithmetic.lean"), <<~LEAN)
      prelude
      import Arithmetic
      theorem sumCorrect : Eq sumFromRuby 22 := Eq.refl 22
    LEAN
    output, status = Open3.capture2e({ "LEAN_PATH" => dir }, "lean", "CheckArithmetic.lean", chdir: dir)
    raise output unless status.success?
    copy = MiniLean::Olean.read(path)
    raise "wrong constant count" unless copy.constant_names.size == base.constant_names.size + 1
    raise "wrong result" unless copy.kernel_whnf(const("sumFromRuby")) == nat(22)
    puts "OLEAN Init.Prelude #{base.constant_names.size} declarations plus sumFromRuby"
  end

  def compare
    Dir.mktmpdir("ruby-module-") do |dir|
      standard_library(dir)
      read_official(dir)
      original = example
      image = MiniLean::Olean.write(original, File.join(dir, "Sample.olean"), module_name: "Sample")
      consumer = File.join(dir, "Consumer.lean")
      File.write(consumer, <<~LEAN)
        prelude
        import Sample
        #check Sample.same
        #check Sample.Box.rec
        #check Quot.lift
        theorem fieldOk : Eq Sample.A Sample.field Sample.x := Eq.refl Sample.A Sample.x
        theorem resultOk : Eq Sample.A Sample.result Sample.x := Eq.refl Sample.A Sample.x
      LEAN
      output, status = Open3.capture2e({ "LEAN_PATH" => dir }, "lean", consumer)
      raise output unless status.success?

      restored = MiniLean::Olean.read(image)
      names = original.constant_names.sort
      raise "name mismatch" unless restored.constant_names.sort == names
      names.each do |name|
        before = original.constant_info(name, include_opaque: true)
        after = restored.constant_info(name, include_opaque: true)
        raise "kind or safety mismatch: #{name}" unless [before.kind, before.safety] == [after.kind, after.safety]
        raise "universe mismatch: #{name}" unless before.levels == after.levels
        raise "lost body: #{name}" unless before.value.nil? == after.value.nil?
      end
      %w[Sample.result Sample.field].each do |name|
        raise "reduction mismatch" unless restored.kernel_whnf(const(name)) == const("Sample.x")
      end
      raise "quotient not initialized" unless restored.quotient_initialized?
      MiniLean::Quotient::KINDS.each_key do |name|
        raise "missing quotient declaration #{name}" unless restored.constant_info(name).kind == :quotient
      end
      raise "wrong universe" unless restored.level_params("Sample.id") == [:u]
      raise "lost hint" unless restored.constant_info("Sample.id").details[:hint] == :abbrev
      # 検査を省略して作った不正な定義でも、保存時の再検査を通過できない。
      broken = original.add_decl_without_checking(:definition, name: "Bad", type: const("Sample.A"),
                                                  value: sort(0), hint: 0)
      previous = File.binread(image)
      begin
        MiniLean::Olean.write(broken, image, module_name: "Sample")
        raise "invalid module accepted"
      rescue MiniLean::Error => error
        raise unless error.message.include?("kernel rejected")
      end
      raise "overwrote good module" unless File.binread(image) == previous
      puts "OLEAN #{names.size} constants checked in Lean and Ruby"
    end
  end
end

OleanProbe.compare if $PROGRAM_NAME == __FILE__
