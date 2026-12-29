# frozen_string_literal: true

require_relative "module_replay"
require_relative "../lib/prelude"

# 宣言の型は upstream.rb で比較する。ここでは本体と展開ヒントも照合する。
module NumericClassProbe
  NAMES = %w[outParam OfNat.ofNat instOfNatNat Add.add instAddNat HAdd.hAdd instHAdd
             NatPow.pow instNatPowNat Pow.pow instPowNat HPow.hPow instHPow].freeze
  module_function

  def compare(rows)
    checker = MiniLean::Prelude.new
    entries = rows.to_h { |_, entry| [entry.fetch("name"), entry] }
    NAMES.each do |name|
      entry = entries.fetch(name)
      signature = Signature.new(name, entry.fetch("type"), entry.fetch("levels"),
                                entry.fetch("body"), nodes: entry.fetch("nodes"))
      info = checker.constant_info(name)
      # 宇宙変数は宣言順にそろえ、束縛名と暗黙引数の指定を除いて木を比較する。
      body = MiniLean::Levels.replace(info.value, info.levels.zip(signature.params).to_h)
      unless MiniLean::Terms.structure(body) == MiniLean::Terms.structure(signature.proof)
        raise "body mismatch: #{name}"
      end
      raise "hint mismatch: #{name}" unless info.details.fetch(:hint).to_s == entry.fetch("hint").to_s
      puts "BODY #{name} ok"
    end
  end
end

if $PROGRAM_NAME == __FILE__
  Dir.chdir(File.expand_path("..", __dir__))
  NumericClassProbe.compare(ModuleReplay.export("Init.Prelude").first)
end
