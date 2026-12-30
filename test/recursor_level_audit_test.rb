# frozen_string_literal: true

require "json"
require "minitest/autorun"
require "stringio"
require_relative "../tools/recursor_level_audit"

class RecursorLevelAuditTest < Minitest::Test
  def family(name, levels, group: [name], indices: 0, nested: 0)
    ["Fixture", { "name" => name, "kind" => "inductive", "levels" => levels,
                  "group" => group, "details" => { "indices" => indices, "nested" => nested } }]
  end

  def recursor(name, levels, group: [name.delete_suffix(".rec")])
    used_levels = levels.empty? ? [] : [levels.first]
    node = used_levels.empty? ? ["sort", 0] : ["sort", ["param", used_levels.first, 0]]
    ["Fixture", { "name" => name, "kind" => "recursor", "levels" => levels, "group" => group,
                  "type" => ["ref", 0], "nodes" => [node] }]
  end

  def recursor_with_used_level(name, levels, used_level, group: [name.delete_suffix(".rec")])
    ["Fixture", { "name" => name, "kind" => "recursor", "levels" => levels, "group" => group,
                  "type" => ["ref", 0], "nodes" => [["sort", ["param", used_level, 0]]] }]
  end

  def audit(*rows)
    input = rows.map { |row| JSON.generate(row) }.join("\n") + "\n"
    RecursorLevelAudit::Auditor.new.audit_io(StringIO.new(input))
  end

  def test_fresh_level_collisions_and_mutual_recursors_match
    names = %w[Left Right]
    rows = names.map { |name| family(name, %w[u u_1], group: names) }
    rows.concat(names.map { |name| recursor("#{name}.rec", %w[u_2 u u_1], group: names) })

    report = audit(*rows)
    assert report.ok?
    assert_equal 2, report.mutual
    assert_equal 2, report.collisions
    assert_equal 2, report.recursors
  end

  def test_equal_length_fresh_name_change_is_rejected
    report = audit(family("Box", %w[u u_1]), recursor("Box.rec", %w[u_3 u u_1]))

    refute report.ok?
    assert_equal 1, report.mismatches.size
    assert_includes report.mismatches.first[1], "expected [\"u_2\", \"u\", \"u_1\"]"
  end

  def test_wrong_base_parameter_order_is_rejected
    report = audit(family("Box", %w[u v]), recursor("Box.rec", %w[u_1 v u]))

    refute report.ok?
    assert_equal 1, report.mismatches.size
  end

  def test_missing_fresh_name_is_rejected_when_type_still_uses_it
    report = audit(family("Box", ["u"]), recursor_with_used_level("Box.rec", ["u"], "u_1"))

    refute report.ok?
    assert_includes report.mismatches.first[1], "uses undeclared level parameters"
  end

  def test_restricted_elimination_uses_only_family_levels
    report = audit(family("Proof", ["u"], indices: 1), recursor_with_used_level("Proof.rec", ["u"], "u"))

    assert report.ok?
    assert_equal 1, report.indexed
    assert_equal 0, report.collisions
  end

  def test_empty_and_unrelated_exports_are_rejected
    [[], [["Fixture", { "name" => "x", "kind" => "definition" }]]].each do |rows|
      input = rows.map { |row| JSON.generate(row) }.join("\n")
      error = assert_raises(ArgumentError) do
        RecursorLevelAudit::Auditor.new.audit_io(StringIO.new(input))
      end
      assert_includes error.message, "no inductive/recursor rows"
    end
  end

  def test_duplicate_recursors_are_rejected
    entry = recursor("Box.rec", ["u"])
    error = assert_raises(ArgumentError) { audit(family("Box", ["u"]), entry, entry) }

    assert_includes error.message, "duplicate recursor row"
  end

  def test_cli_export_header_detects_omitted_recursor_rows
    require "tmpdir"
    require "digest/sha2"
    family_row = family("Box", ["u"])
    recursor_row = recursor("Box.rec", ["u_1", "u"])
    original = [family_row, recursor_row].map { |row| JSON.generate(row) + "\n" }.join
    Dir.mktmpdir do |directory|
      path = File.join(directory, "modules.jsonl")
      File.binwrite(path, original)
      File.write("#{path}.header", "#{Digest::SHA256.hexdigest(original)}\nMODULES [\"Fixture\"]\nEXPORTED 2\n")
      File.write(path, JSON.generate(family_row) + "\n")

      error = assert_raises(ArgumentError) { RecursorLevelAudit.audit_file(path) }
      assert_equal "export header mismatch: #{path}", error.message
    end
  end

  def test_cli_rejects_rows_from_modules_outside_the_export_header
    require "tmpdir"
    require "digest/sha2"
    rows = [family("Box", ["u"]), recursor("Box.rec", ["u_1", "u"])].map do |row|
      ["Unrelated", row.fetch(1)]
    end
    source = rows.map { |row| JSON.generate(row) + "\n" }.join
    Dir.mktmpdir do |directory|
      path = File.join(directory, "modules.jsonl")
      File.binwrite(path, source)
      File.write("#{path}.header", "#{Digest::SHA256.hexdigest(source)}\nMODULES [\"Expected\"]\nEXPORTED 2\n")

      error = assert_raises(ArgumentError) { RecursorLevelAudit.audit_file(path) }
      assert_equal "export rows reference modules outside the header: #{path}", error.message
    end
  end
end
