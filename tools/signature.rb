# frozen_string_literal: true

require_relative "../lib/levels"

# 宇宙変数を宣言順に改名する。型とコンストラクタで元の変数名が違ってもよい。
class Signature
  attr_reader :name, :type, :params, :proof

  def initialize(name, type, names, proof = nil, nodes: nil, atoms: nil, preserve_levels: false)
    @name = name
    @params = preserve_levels ? names.map(&:to_sym) : names.each_index.map { |i| :"level#{i}" }
    @mapping = names.zip(params).to_h
    @parameter_nodes = {}
    @nodes = []
    nodes&.each do |row|
      term = decode(row)
      @nodes << (atoms ? share_atom(atoms, term) : term)
    end
    @type = decode(type)
    @proof = decode(proof) if proof
  end

  # 同じ表から出力した宇宙引数を、宣言と同じ参照番号で復元する。
  def decode_levels(arguments)
    arguments.map { |level| decode(level) }
  end

  def replay(checker)
    raise "missing proof" unless @proof
    checker.polymorphic(name, params, type, @proof, opaque: true)
  end

  def compare(checker, exact_binders: false)
    if exact_binders
      info = checker.constant_info(name)
      generated = MiniLean::Levels.replace(info.type, info.levels.zip(params).to_h)
      raise "signature mismatch for #{name}" unless MiniLean::Levels.same_tree?(generated, type)
    end
    checker.with_levels(params) do
      checker.universe(type)
      checker.check(checker.const(name, *params), type)
    end
  end

  # 公式の規則と生成した規則の宇宙変数を宣言順に対応させる。
  def compare_rules(checker, rows, exact_binders: false)
    info = checker.constant_info(name)
    rules = info.details.fetch(:rules)
    raise "rule count mismatch for #{name}" unless rules.size == rows.size
    mapping = info.levels.zip(params).to_h
    if exact_binders && !MiniLean::Levels.same_tree?(MiniLean::Levels.replace(info.type, mapping), type)
      raise "recursor type mismatch for #{name}"
    end
    rules.zip(rows).each do |rule, (ctor, fields, rhs)|
      unless rule.fetch(:constructor) == ctor && rule.fetch(:fields) == fields
        raise "rule header mismatch for #{name} at #{ctor}"
      end
      generated = MiniLean::Levels.replace(rule.fetch(:rhs), mapping)
      expected = decode(rhs)
      unless exact_binders
        generated = MiniLean::Terms.structure(generated)
        expected = MiniLean::Terms.structure(expected)
      end
      unless MiniLean::Levels.same_tree?(generated, expected)
        raise "rule body mismatch for #{name} at #{ctor}"
      end
    end
  end

  private

  # 子を持たない頻出の式だけ共有する。深い証明の配列全体をハッシュ化しない。
  # var の番号が同じでも、その型は文脈によって異なる。型のキャッシュは別に持つ。
  def share_atom(atoms, term)
    case term
    in ["const", String, []]
      term[1] = -term[1]
      term[2].freeze
    in ["var" | "sort", Integer]
      # 数値だけなので内側に凍結する配列はない。
    else
      return term
    end
    atoms[term] ||= term.freeze
  end

  def decode(tree)
    case tree
    # Export.lean の従来の文字列形式で匿名名は "[anonymous]"。
    # これは実名文字列ではないので、省略形へ戻して Name.anonymous を保つ。
    in ["lam" | "pi" => tag, domain, body, "[anonymous]", "default"]
      [tag, decode(domain), decode(body)]
    in ["lam" | "pi" => tag, domain, body, "[anonymous]", String => info]
      [tag, decode(domain), decode(body), MiniLean::Names::StructuredName.anonymous, info]
    in ["let", type, value, body, "[anonymous]"]
      ["let", decode(type), decode(value), decode(body)]
    in ["let", type, value, body, "[anonymous]", false]
      ["let", decode(type), decode(value), decode(body)]
    in ["let", type, value, body, "[anonymous]", true]
      ["let", decode(type), decode(value), decode(body), MiniLean::Names::StructuredName.anonymous, true]
    in ["mdata", data, body]
      # 注釈は順序付きのキーと値。項の参照や宇宙変数として解釈しない。
      ["mdata", data, decode(body)]
    in ["ref", Integer => index] if index >= 0 && index < @nodes.length
      @nodes[index]
    in ["ref", *]
      raise "invalid term reference in #{name}"
    in ["param", key] then @mapping.fetch(key)
    in ["param", key, Integer => id] if id >= 0
      label = @mapping.fetch(key)
      parameter = @parameter_nodes[id] ||= MiniLean::Levels::Parameter.new(label)
      raise "conflicting parameter reference in #{name}" unless parameter.name == label
      parameter
    in ["param", *]
      raise "invalid parameter reference in #{name}"
    in ["levelMVar", key] then [:mvar, key]
    in ["succ", a] then [:succ, decode(a)]
    in ["max" | "imax" => op, a, b] then [op.to_sym, decode(a), decode(b)]
    in Array then tree.map { |child| decode(child) }
    in nil then raise "unsupported expression in #{name}"
    else tree
    end
  end
end
