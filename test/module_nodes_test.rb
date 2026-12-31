# frozen_string_literal: true

require "minitest/autorun"
require "tmpdir"
require_relative "../tools/module_nodes"

class ModuleNodesTest < Minitest::Test
  def test_buffered_line_iterator_keeps_byte_offsets_large_lines_and_tail
    prefix = "skip-前置き\n".b
    large = ("雪".encode("UTF-8") + ("x" * (ModuleNodes::READ_BUFFER_SIZE + 37)) + "\n").b
    tail = "末尾🌱".encode("UTF-8").b

    Dir.mktmpdir do |directory|
      path = File.join(directory, "modules.jsonl")
      File.binwrite(path, prefix + large + tail)
      lines = ModuleNodes.each_line(path, offset: prefix.bytesize).to_a

      assert_equal [[large, prefix.bytesize], [tail, prefix.bytesize + large.bytesize]], lines
      assert_equal large.bytesize, lines.first.first.bytesize
      assert lines.first.first.dup.force_encoding("UTF-8").valid_encoding?
      assert lines.last.first.dup.force_encoding("UTF-8").valid_encoding?
    end
  end

  def test_read_rows_keeps_nonzero_offsets_and_utf8_names
    prefix = "skip\n".b
    payload = JSON.generate(["Init.Sample", { "name" => "雪🌱", "nodes" => [] }]).b

    Dir.mktmpdir do |directory|
      path = File.join(directory, "modules.jsonl")
      File.binwrite(path, prefix + payload)
      source, entry = ModuleNodes.read_rows(path, offset: prefix.bytesize).fetch(0)

      assert_equal "Init.Sample", source
      assert_equal "雪🌱", entry.fetch("name")
      open_files = {}
      assert_equal [], entry.fetch("nodes").read_from(open_files)
      open_files.each_value(&:close)
    end
  end
end
