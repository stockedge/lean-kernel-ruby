# frozen_string_literal: true

require "open3"
require "json"
require "tempfile"
require_relative "../lib/prelude"

module InfoProbe
  extend MiniLean::Terms
  module_function

  def compare
    output, status = Tempfile.create(["info", ".lean"]) do |script|
      source = File.read(File.join(__dir__, "ConstantInfo.lean"), encoding: "UTF-8")
      export = File.read(File.join(__dir__, "Export.lean"), encoding: "UTF-8")
      script.write(source.sub("open Lean") { export })
      script.flush
      Open3.capture2e("lean", script.path)
    end
    abort output unless status.success?
    k = MiniLean::Prelude.new
    n = const("Nat")
    k.declare("SampleO", n, nat(1), opaque: true)
    k.theorem("SampleT", app(const("Eq", 1), n, nat(0), nat(0)), app(const("Eq.refl", 1), n, nat(0)))
    k.definition("SampleD", n, nat(2))
    rows = %w[SampleO SampleT SampleD Nat Nat.succ Nat.rec Quot Quot.sound].map do |name|
      c = k.constant_info(name)
      full = k.constant_info(name, include_opaque: true)
      "INFO #{name} #{c.kind} #{c.levels.size} #{!c.value.nil?} #{!full.value.nil?}"
    end
    official = output.lines.grep(/^INFO /).map(&:strip)
    abort "Lean: #{official - rows}, Ruby: #{rows - official}" unless rows == official
    puts rows
    heads = %w[SampleO SampleT].map do |name|
      head, = spine(k.whnf(const(name)))
      "HEAD #{name} #{head.fetch(1)}"
    end
    abort "WHNF mismatch: #{heads}" unless heads == output.lines.grep(/^HEAD /).map(&:strip)
    puts heads
    quotient = %w[Quot Quot.mk Quot.lift Quot.ind].map do |name|
      "QUOTKIND #{name} #{k.find_constant(name).details.fetch(:quot_kind)}"
    end
    abort "quotient kind mismatch" unless quotient == output.lines.grep(/^QUOTKIND /).map(&:strip)
    puts quotient
    metadata = family_rows(k)
    expected = output.lines.grep(/^META /).map(&:strip)
    abort "Lean: #{expected - metadata}, Ruby: #{metadata - expected}" unless expected == metadata
    puts metadata
    rules = %w[Nat List Eq Fan LeftBox RightBox].flat_map do |name|
      info = k.constant_info("#{name}.rec")
      mapping = info.levels.to_h { |u| [u, 1] }
      info.details.fetch(:rules).map do |rule|
        rhs = MiniLean::Levels.replace(rule.fetch(:rhs), mapping)
        [info.name, rule.fetch(:constructor), rule.fetch(:fields), rhs]
      end
    end
    official_rules = output.lines.grep(/^RULE /).map { |line| JSON.parse(line.delete_prefix("RULE ")) }
    abort "rule count mismatch" unless rules.size == official_rules.size
    rules.zip(official_rules).each do |ruby, lean|
      unless ruby.take(3) == lean.take(3) && MiniLean::Terms.structure(ruby.last) == MiniLean::Terms.structure(lean.last)
        abort "rule mismatch: #{ruby.take(2)}"
      end
    end
    puts "RULE #{rules.size} computation rules"
  end

  def install_families(k)
    fan = const("Fan")
    n = const("Nat")
    k.inductive({ "Fan" => [sort(1), { "Fan.mk" => pi(pi(n, fan), fan) }] })
    k.inductive({
      "LeftBox" => [sort(1), { "LeftBox.mk" => pi(n, const("LeftBox")) }],
      "RightBox" => [sort(1), { "RightBox.mk" => const("RightBox") }]
    })
  end

  def family_rows(k)
    install_families(k)
    %w[Nat List Eq Fan LeftBox RightBox].flat_map do |name|
      d = k.constant_info(name).details
      all = "[#{d.fetch(:all).join(', ')}]"
      ctors = d.fetch(:constructors)
      flags = d.fetch_values(:params, :indices, :nested, :recursive, :reflexive)
      rows = ["META #{name} #{flags.join(' ')} #{all} [#{ctors.join(', ')}]"]
      ctors.each do |ctor|
        fields = k.constant_info(ctor).details.fetch_values(:inductive, :index, :params, :fields)
        rows << "META #{ctor} #{fields.join(' ')}"
      end
      rec = k.constant_info("#{name}.rec").details
      counts = rec.fetch_values(:params, :indices, :motives, :minors, :k)
      rows << "META #{name}.rec #{counts.join(' ')} [#{rec.fetch(:all).join(', ')}]"
    end
  end
end

InfoProbe.compare if $PROGRAM_NAME == __FILE__
