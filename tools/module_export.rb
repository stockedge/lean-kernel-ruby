# frozen_string_literal: true

require "json"
require "digest/sha2"
require_relative "module_nodes"
require_relative "../lib/import_graph"

# 宣言の列と、その列を出力した Lean 環境のモジュール番号を一緒に運ぶ。
# Array の各要素は従来どおり [モジュール名, 宣言]。
class ModuleExport < Array
  ImportHeader = Data.define(:names, :origins, :extras, :expected_extras, :has_imports)
  attr_reader :module_names, :root_modules, :origins, :extra_origins, :extras, :access

  # 宣言のファイルだけが書き換わったとき、古いモジュール番号を混ぜない。
  def self.save_header(path, output)
    lines = output.lines.grep(/^(MODULES|EXTRA|CODEGEN|EXPORTED|ROOTS|SURFACE|EDGES|EFFECTIVE|IMODULES|IEXTRA|IRNAMES) /)
    File.binwrite("#{path}.header", Digest::SHA256.file(path).hexdigest + "\n" + lines.join)
  end

  def self.read(path)
    digest, output = File.read("#{path}.header", encoding: "UTF-8").split("\n", 2)
    raise "module header does not match declarations" unless Digest::SHA256.file(path).hexdigest == digest
    rows = ModuleNodes.read_rows(path)
    raise "incomplete export" unless output.lines.map(&:strip).include?("EXPORTED #{rows.size}") && rows.any?
    new(rows, output)
  end

  def initialize(rows, output)
    super(rows)
    lines = output.lines
    resolve_visibility(lines) if lines.any? { |line| line.start_with?("ROOTS ") }
    root_line = lines.find { |line| line.start_with?("ROOTS ") }
    @root_modules = if root_line
                      JSON.parse(root_line.delete_prefix("ROOTS ")).map(&:first)
                    else
                      []
                    end
    header = lines.find { |line| line.start_with?("MODULES ") }
    raise "missing module names" unless header
    @module_names = JSON.parse(header.delete_prefix("MODULES "))
    indices = @module_names.each_with_index.to_h
    @origins = {}
    each do |source, entry|
      remember_first(@origins, entry.fetch("name"), indices.fetch(source))
    end
    # 出力範囲外で先に読み込んだ宣言があれば、その番号を優先する。
    lines.grep(/^EXTRA /).each do |line|
      source, name = JSON.parse(line.delete_prefix("EXTRA "))
      remember_first(@origins, name, indices.fetch(source)) if @origins.key?(name)
    end
    @extras = lines.grep(/^CODEGEN /).map { |line| JSON.parse(line.delete_prefix("CODEGEN ")) }
    @extra_origins = {}
    @extras.each do |source, name, _, _|
      remember_first(@extra_origins, name, indices.fetch(source))
    end
  end

  def environment_options
    { module_names: module_names, origins: origins, extra_origins: extra_origins, import_header: @import_header }
  end

  # 出所は最初の宣言。型と証明は各環境で見える候補から選ぶ。
  def proof_source(name, exporting: false)
    sources = exporting ? @public_proof_sources : @proof_sources
    sources&.fetch(name, nil)&.last
  end

  private

  def read_import_header(lines, roots, plan)
    header = lines.find { |line| line.start_with?("IMODULES ") }
    return unless header

    expected = JSON.parse(header.delete_prefix("IMODULES "))
    names = plan.names
    # 旧ヘッダーには meta import の記録がないため、その版の番号を引き継ぐ。
    names = expected if roots.any? && !roots.first.last.last.is_a?(Array)
    unless names == expected
      i = (0...[names.size, expected.size].max).find { |index| names[index] != expected[index] }
      raise "module order mismatch at #{i}: Ruby #{names[i].inspect}, Lean #{expected[i].inspect}"
    end
    observed = {}
    expected = {}
    lines.grep(/^IEXTRA /).each do |line|
      name, index, result = JSON.parse(line.delete_prefix("IEXTRA "))
      observed[name] = index
      expected[name] = result
    end
    tables = lines.grep(/^IRNAMES /).to_h do |line|
      source, ordinary, ir = JSON.parse(line.delete_prefix("IRNAMES "))
      [source, [ordinary, ir]]
    end
    # 旧形式には選択前の二つの表がない。新形式でだけ独立に計算できる。
    extras = tables.empty? ? observed : plan.extra_origins(tables)
    unless extras == observed
      key = (extras.keys | observed.keys).find { |name| extras[name] != observed[name] }
      raise "auxiliary origin mismatch for #{key}: Ruby #{extras[key].inspect}, Lean #{observed[key].inspect}"
    end
    @import_header = ImportHeader.new(names, {}, extras, expected, !roots.empty?)
    names.each_with_index.to_h
  end

  # 旧形式は [名前, [public, all]]。新形式は末尾に meta の指定も持つ。
  def decode_edges(edges)
    edges.map do |name, (public_edge, flags)|
      all, meta = flags
      [name, public_edge, all, meta || false]
    end
  end

  def resolve_visibility(lines)
    roots = JSON.parse(lines.find { |line| line.start_with?("ROOTS ") }.delete_prefix("ROOTS "))
    dependencies = lines.grep(/^EDGES /).to_h do |line|
      name, edges = JSON.parse(line.delete_prefix("EDGES "))
      [name, decode_edges(edges)]
    end
    plan = MiniLean::ImportGraph.new(dependencies).plan(decode_edges(roots))
    @access = plan.access
    actual = @access.transform_values { |state| [state.exported, state.all] }
    expected = JSON.parse(lines.find { |line| line.start_with?("EFFECTIVE ") }.delete_prefix("EFFECTIVE ")).to_h
    raise "import graph mismatch: #{(actual.to_a - expected.to_a).first} vs #{(expected.to_a - actual.to_a).first}" unless actual == expected
    public_names = {}
    internal_names = {}
    indices = read_import_header(lines, roots, plan)
    candidates = {}
    each { |_, entry| candidates[entry["name"]] = true if %w[theorem axiom].include?(entry["kind"]) }
    @proof_sources = {}
    @public_proof_sources = {}
    remember_proof = lambda do |sources, name, source, kind|
      next unless indices && candidates[name]

      # 定理の本体があれば優先し、同じ種別なら後のモジュールの型を残す。
      rank = [kind == "full" ? 1 : 0, indices.fetch(source)]
      previous = sources[name]
      if !previous || (rank <=> previous.first).positive?
        sources[name] = [rank, source]
      end
    end
    lines.grep(/^SURFACE /).each do |line|
      source, declarations = JSON.parse(line.delete_prefix("SURFACE "))
      access = @access[source]
      next unless access

      declarations.each do |name, kind|
        remember_proof.call(@proof_sources, name, source, kind)
        remember_proof.call(@public_proof_sources, name, source, kind) if access.exported
        remember_first(@import_header.origins, name, indices.fetch(source)) if indices
        # 同名の公理と本体があるときは本体を優先する。
        public_names[name] = kind if access.exported && public_names[name] != "full"
        internal_names[name] = kind unless internal_names[name] == "full"
      end
    end
    # import all で届いたモジュールだけは、公開表にない宣言や本体も取り込む。
    each do |source, entry|
      next unless @access[source]&.all

      kind = entry.fetch("kind") == "axiom" ? (entry.fetch("unsafe") ? "unsafe_axiom" : "axiom") : "full"
      name = entry.fetch("name")
      remember_proof.call(@proof_sources, name, source, kind)
      remember_first(@import_header.origins, name, indices.fetch(source)) if indices
      internal_names[name] = kind unless internal_names[name] == "full"
    end
    each do |_, entry|
      name = entry.fetch("name")
      computed = public_names.fetch(name, "hidden")
      expected = entry.fetch("visibility")
      raise "visibility mismatch for #{name}: #{computed} vs #{expected}" unless computed == expected
      entry["visibility"] = computed
      next unless entry.key?("internal") # 旧形式には内部表の比較結果がない。

      internal = internal_names.fetch(name, "hidden")
      raise "internal mismatch for #{name}: #{internal} vs #{entry['internal']}" unless internal == entry["internal"]
      entry["internal"] = internal
    end
  end

  def remember_first(table, name, index)
    table[name] = index if !table.key?(name) || index < table.fetch(name)
  end
end
