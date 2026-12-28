# frozen_string_literal: true

require "digest/sha2"
require "json"

# 全宣言の依存関係を先に読み、式の表は検査する宣言の分だけ開く。
class ModuleNodes
  def self.read_rows(path)
    offset = 0
    File.open(path, "rb") do |file|
      file.each_line.map do |line|
        # 定数名と式のタグは宣言をまたいで何度も現れる。凍結して同じ文字列を共有する。
        source, entry = JSON.parse(line, max_nesting: false, freeze: true)
        raise "missing node table" unless entry["nodes"].is_a?(Array)

        # 表の差し替えと負例試験には、最上位だけ書き換えられればよい。
        entry = entry.dup
        entry["nodes"] = new(path, offset, line)
        offset += line.bytesize
        [source, entry]
      end
    end
  end

  def initialize(path, offset, line)
    @path = path
    @offset = offset
    @size = line.bytesize
    @digest = Digest::SHA256.digest(line)
  end

  def each(&block) = nodes.each(&block)

  # 異なるモジュールから届いた同名の宣言は、式の内容で比較する。
  def ==(other)
    equal?(other) || (other.is_a?(ModuleNodes) && nodes == other.nodes)
  end

  protected

  def nodes
    line = File.binread(@path, @size, @offset)
    unless line && Digest::SHA256.digest(line) == @digest
      raise "module export changed during replay"
    end
    JSON.parse(line, max_nesting: false, freeze: true).last.fetch("nodes")
  end
end
