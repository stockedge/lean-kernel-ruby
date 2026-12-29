# frozen_string_literal: true

require "json"
require "digest/sha2"
require_relative "module_nodes"

# 宣言の列と、その列を出力した Lean 環境のモジュール番号を一緒に運ぶ。
# Array の各要素は従来どおり [モジュール名, 宣言]。
class ModuleExport < Array
  attr_reader :module_names, :origins, :extra_origins, :extras

  # 宣言のファイルだけが書き換わったとき、古いモジュール番号を混ぜない。
  def self.save_header(path, output)
    lines = output.lines.grep(/^(MODULES|EXTRA|CODEGEN|EXPORTED) /)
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
    { module_names: module_names, origins: origins, extra_origins: extra_origins }
  end

  private

  def remember_first(table, name, index)
    table[name] = index if !table.key?(name) || index < table.fetch(name)
  end
end
