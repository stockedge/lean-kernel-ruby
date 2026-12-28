# frozen_string_literal: true

# 宇宙変数を宣言順に改名する。型とコンストラクタで元の変数名が違ってもよい。
class Signature
  attr_reader :name, :type, :params, :proof

  def initialize(name, type, names, proof = nil, nodes: nil)
    @name = name
    @params = names.each_index.map { |i| :"level#{i}" }
    @mapping = names.zip(params).to_h
    @nodes = []
    nodes&.each { |row| @nodes << decode(row) }
    @type = decode(type)
    @proof = decode(proof) if proof
  end

  def replay(checker)
    raise "missing proof" unless @proof
    checker.polymorphic(name, params, type, @proof, opaque: true)
  end

  def compare(checker)
    checker.with_levels(params) do
      checker.universe(type)
      checker.check(checker.const(name, *params), type)
    end
  end

  private

  def decode(tree)
    case tree
    in ["ref", Integer => index] if index >= 0 && index < @nodes.length
      @nodes[index]
    in ["ref", *]
      raise "invalid term reference in #{name}"
    in ["param", key] then @mapping.fetch(key)
    in ["succ", a] then [:succ, decode(a)]
    in ["max" | "imax" => op, a, b] then [op.to_sym, decode(a), decode(b)]
    in Array then tree.map { |child| decode(child) }
    in nil then raise "unsupported expression in #{name}"
    else tree
    end
  end
end
