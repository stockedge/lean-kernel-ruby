# frozen_string_literal: true

require "json"
require "digest/sha2"
require "set"
require_relative "../lib/checker"

module RecursorLevelAudit
  Report = Data.define(:families, :recursors, :indexed, :nested, :mutual, :collisions,
                       :rows, :digest, :sources, :mismatches) do
    def ok? = mismatches.empty?
  end

  class Auditor
    def initialize(checker: MiniLean::Checker.new)
      @checker = checker
    end

    # Read the exported JSONL once. Non-inductive rows can be hundreds of MB of
    # proof/expression data, so inspect their kind token before parsing JSON.
    def audit_io(io, label: "<stream>", require_recursor: true)
      families = {}
      family_rows = []
      recursors = []
      seen_families = Set.new
      seen_recursors = Set.new
      sources = Set.new
      digest = Digest::SHA256.new
      row_count = 0

      io.each_line.with_index(1) do |line, line_number|
        digest.update(line)
        row_count += 1
        next unless line.match?(/"kind"\s*:\s*"(?:inductive|recursor)"/)

        pair = JSON.parse(line)
        unless pair.is_a?(Array) && pair.size == 2 && pair[0].is_a?(String) && pair[1].is_a?(Hash)
          raise ArgumentError, "invalid export row at #{label}:#{line_number}"
        end
        source, entry = pair
        kind = entry["kind"]
        next unless %w[inductive recursor].include?(kind)

        sources << source
        validate_name_and_levels(entry, label, line_number)
        if kind == "inductive"
          key = [source, entry.fetch("name")]
          raise ArgumentError, "duplicate inductive row at #{label}:#{line_number}: #{key.join(':')}" unless seen_families.add?(key)

          families[key] = entry.fetch("levels")
          family_rows << entry
        else
          key = [source, entry.fetch("name")]
          raise ArgumentError, "duplicate recursor row at #{label}:#{line_number}: #{key.join(':')}" unless seen_recursors.add?(key)

          unless entry["nodes"].is_a?(Array) && entry["type"].is_a?(Array)
            raise ArgumentError, "recursor type graph missing at #{label}:#{line_number}"
          end
          recursors << [source, entry]
        end
      rescue JSON::ParserError => error
        raise ArgumentError, "invalid JSON at #{label}:#{line_number}: #{error.message}"
      end

      if require_recursor && (family_rows.empty? || recursors.empty?)
        raise ArgumentError, "export has no inductive/recursor rows: #{label}"
      end

      mismatches = []
      collisions = 0
      recursors.each do |source, entry|
        name = entry.fetch("name")
        group = entry.fetch("group")
        bases = group.map { |family| families[[source, family]] }
        if bases.any?(&:nil?) || bases.uniq.size != 1
          mismatches << [name, "missing or inconsistent inductive group levels", group, bases]
          next
        end

        base = bases.first
        actual = entry.fetch("levels")
        used = type_level_parameters(entry)
        unbound = used - actual
        unless unbound.empty?
          mismatches << [name, "type uses undeclared level parameters #{unbound.inspect}", group, base]
          next
        end
        next if actual == base # Prop-restricted elimination has no fresh motive level.

        candidate = @checker.send(:fresh_output_level, base.map(&:to_sym)).to_s
        collisions += 1 unless candidate == "u"
        expected = [candidate, *base]
        mismatches << [name, "expected #{expected.inspect}, got #{actual.inspect}", group, base] unless actual == expected
        if actual == expected && !used.include?(candidate)
          mismatches << [name, "fresh motive level #{candidate} is unused by its type", group, base]
        end
      end

      Report.new(family_rows.size, recursors.size,
                 family_rows.count { |entry| entry.dig("details", "indices").to_i.positive? },
                 family_rows.count { |entry| entry.dig("details", "nested").to_i.positive? },
                 family_rows.count { |entry| entry.fetch("group").size > 1 },
                 collisions, row_count, digest.hexdigest, sources.freeze, mismatches.freeze)
    end

    private

    def validate_name_and_levels(entry, label, line_number)
      unless entry["name"].is_a?(String) && entry["levels"].is_a?(Array) &&
          entry["levels"].all? { |name| name.is_a?(String) }
        raise ArgumentError, "invalid name or levels at #{label}:#{line_number}"
      end
      if entry["kind"] == "inductive"
        details = entry["details"]
        group = entry["group"]
        unless details.is_a?(Hash) && details["indices"].is_a?(Integer) && details["nested"].is_a?(Integer) &&
            group.is_a?(Array) && group.all? { |name| name.is_a?(String) }
          raise ArgumentError, "invalid inductive details at #{label}:#{line_number}"
        end
        return
      end

      unless entry["group"].is_a?(Array) && !entry["group"].empty? &&
          entry["group"].all? { |name| name.is_a?(String) }
        raise ArgumentError, "invalid recursor group at #{label}:#{line_number}"
      end
    end

    def type_level_parameters(entry)
      nodes = entry.fetch("nodes")
      pending = [entry.fetch("type")]
      seen = Set.new
      names = Set.new
      until pending.empty?
        term = pending.pop
        next unless term.is_a?(Array)

        tag = term.first
        case tag
        when "ref"
          index = term.fetch(1)
          raise ArgumentError, "invalid recursor node reference in #{entry.fetch('name')}" unless index.is_a?(Integer) && index >= 0 && index < nodes.size
          next unless seen.add?(index)

          pending << nodes.fetch(index)
        when "sort"
          collect_level_names(term.fetch(1), names)
        when "const"
          term.fetch(2).each { |level| collect_level_names(level, names) }
        when "app", "pi", "lam"
          pending.concat(term.values_at(1, 2))
        when "let"
          pending.concat(term.values_at(1, 2, 3))
        when "proj"
          pending << term.fetch(3)
        when "mdata"
          pending << term.fetch(2)
        when "var", "nat", "str"
          nil
        else
          raise ArgumentError, "unsupported recursor type node #{tag.inspect} in #{entry.fetch('name')}"
        end
      end
      names
    end

    def collect_level_names(level, names)
      pending = [level]
      until pending.empty?
        part = pending.pop
        next unless part.is_a?(Array)

        case part.first
        when "param"
          names << part.fetch(1)
        when "succ"
          pending << part.fetch(1)
        when "max", "imax"
          pending.concat(part.values_at(1, 2))
        when "levelMVar"
          nil
        else
          raise ArgumentError, "unsupported universe level node #{part.first.inspect}"
        end
      end
    end
  end

  module_function

  def audit_file(path)
    report = File.open(path, "rb") do |input|
      Auditor.new.audit_io(input, label: path, require_recursor: false)
    end
    header_path = "#{path}.header"
    header = File.read(header_path, encoding: "UTF-8")
    expected_digest, contents = header.split("\n", 2)
    expected_rows = contents&.lines&.grep(/\AEXPORTED \d+\s*\z/)&.map { |line| line[/\d+/].to_i }
    unless expected_digest == report.digest && expected_rows&.size == 1 && expected_rows.first == report.rows
      raise ArgumentError, "export header mismatch: #{path}"
    end
    module_lines = contents.lines.grep(/\AMODULES /)
    unless module_lines.size == 1
      raise ArgumentError, "export module header missing or duplicated: #{path}"
    end
    module_names = JSON.parse(module_lines.first.delete_prefix("MODULES "))
    unless module_names.is_a?(Array) && module_names.all? { |name| name.is_a?(String) } &&
        (report.sources - module_names.to_set).empty?
      raise ArgumentError, "export rows reference modules outside the header: #{path}"
    end
    if report.families.zero? || report.recursors.zero?
      raise ArgumentError, "export has no inductive/recursor rows: #{path}"
    end
    report
  end
end

if $PROGRAM_NAME == __FILE__
  if ARGV.size != 1
    abort "usage: ruby tools/recursor_level_audit.rb PATH/TO/modules.jsonl"
  end

  begin
    report = RecursorLevelAudit.audit_file(ARGV.fetch(0))
rescue ArgumentError, SystemCallError => error
    abort error.message
  end
  puts "families=#{report.families} recursors=#{report.recursors} indexed=#{report.indexed} " \
       "nested=#{report.nested} mutual=#{report.mutual} fresh_name_collisions=#{report.collisions} " \
       "rows=#{report.rows} mismatches=#{report.mismatches.size}"
  report.mismatches.each { |mismatch| warn mismatch.inspect }
  exit(report.ok? ? 0 : 1)
end
