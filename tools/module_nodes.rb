# frozen_string_literal: true

require "digest/sha2"
require "json"

# 全宣言の依存関係を先に読み、式の表は検査する宣言の分だけ開く。
class ModuleNodes
  # File#each_line の小さな既定 read buffer は巨大 export で syscall が多くなる。
  # 8 MiB 単位で読むが、JSON 行の開始位置は UTF-8 文字数でなく byte offset で保つ。
  READ_BUFFER_SIZE = 8 * 1024 * 1024

  def self.each_line(path, offset: 0, buffer_size: READ_BUFFER_SIZE)
    return enum_for(__method__, path, offset: offset, buffer_size: buffer_size) unless block_given?
    raise ArgumentError, "buffer size must be positive" unless buffer_size.is_a?(Integer) && buffer_size.positive?

    File.open(path, "rb") do |file|
      file.seek(offset, IO::SEEK_SET)
      pending = +"".b
      line_offset = offset
      loop do
        chunk = file.read(buffer_size)
        break unless chunk

        pending << chunk
        cursor = 0
        while (newline = pending.index("\n", cursor))
          finish = newline + 1
          line = pending.byteslice(cursor, finish - cursor)
          yield line, line_offset
          line_offset += line.bytesize
          cursor = finish
        end
        if cursor.positive?
          pending = pending.byteslice(cursor, pending.bytesize - cursor) || +"".b
        end
      end
      yield pending, line_offset unless pending.empty?
    end
  end

  def self.read_rows(path, offset: 0)
    each_line(path, offset: offset).map do |line, line_offset|
      # 定数名と式のタグは宣言をまたいで何度も現れる。凍結して同じ文字列を共有する。
      source, entry = JSON.parse(line, max_nesting: false, freeze: true)
      raise "missing node table" unless entry["nodes"].is_a?(Array)

      # 表の差し替えと負例試験には、最上位だけ書き換えられればよい。
      entry = entry.dup
      entry["nodes"] = new(path, line_offset, line)
      [source, entry]
    end
  end

  def initialize(path, offset, line)
    @path = path
    @offset = offset
    @size = line.bytesize
    @digest = Digest::SHA256.digest(line)
  end

  def each(&block) = nodes.each(&block)

  # ファイルを開くのは再検査中に一度だけ。式そのものは必要な行だけ復元する。
  def read_from(files)
    file = files[@path] ||= File.open(@path, "rb")
    file.seek(@offset)
    decode(file.read(@size))
  end

  # 異なるモジュールから届いた同名の宣言は、式の内容で比較する。
  def ==(other)
    equal?(other) || (other.is_a?(ModuleNodes) && nodes == other.nodes)
  end

  protected

  def nodes
    decode(File.binread(@path, @size, @offset))
  end

  private

  def decode(line)
    unless line && Digest::SHA256.digest(line) == @digest
      raise "module export changed during replay"
    end
    JSON.parse(line, max_nesting: false, freeze: true).last.fetch("nodes")
  end
end
