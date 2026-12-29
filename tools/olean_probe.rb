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
  end

  def compare
    Dir.mktmpdir("ruby-module-") do |dir|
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
