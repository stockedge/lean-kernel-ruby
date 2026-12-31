# frozen_string_literal: true

require "json"
require "digest/sha2"
require "open3"
require "fileutils"
require_relative "../lib/checker"
require_relative "signature"
require_relative "module_nodes"
require_relative "module_export"
require_relative "import_conflicts"

# 公式モジュールの宣言を空の環境から再構築する。依存先を飛ばして公理化しない。
class ModuleReplay
  # 名前は import 文と出力先の両方に使う。空要素や改行、パス区切りは許可しない。
  TARGET = /\A(?:Init|Std|Lean)(?:\.[A-Za-z0-9_]+)*\z/
  # 同じ命題に複数の証明が付く場合は、登録前にすべての証明を検査する。
  def self.merge_modules(rows)
    groups = rows.group_by { |_, entry| entry.fetch("name") }
    conflicts = ImportConflicts.new(groups)
    groups.map do |name, candidates|
      source = rows.proof_source(name) if rows.is_a?(ModuleExport)
      public_source = rows.proof_source(name, exporting: true) if rows.is_a?(ModuleExport)
      by_source = candidates.to_h
      raise "duplicate declaration in one module: #{name}" unless by_source.size == candidates.size

      winner = conflicts.resolve(name, by_source.values)
      internal = source ? by_source.fetch(source) : winner
      published = public_source ? by_source.fetch(public_source) : internal
      if !rows.is_a?(ModuleExport) && candidates.size > 1
        published = conflicts.public_candidate(by_source.values) || internal
      end
      # 利用側に公理しか見えなくても、再検査では元の証明を検査する。
      selected = internal["kind"] == "axiom" && winner["kind"] == "theorem" ? winner : internal
      raise "wrong imported type: #{name}" if internal["differentType"]
      raise "wrong public type: #{name}" if published["differentPublicType"]
      raise "wrong imported proof: #{name}" if selected["differentProof"]
      raise "wrong public proof: #{name}" if published["differentPublicProof"]
      # 公理には検査する証明がない。定理と重なれば定理の証明を必ず検査する。
      alternatives = by_source.values.select { |entry| entry["kind"] == "theorem" && entry != selected }.uniq
      next selected if alternatives.empty? && selected.equal?(published) && selected.equal?(internal)

      deps = [selected, *alternatives].flat_map { |entry| entry.fetch("deps") }.uniq
      merged = selected.merge("deps" => deps, "alternatives" => alternatives)
      if published.key?("visibility")
        # 公理の「全体」は型だけ。内部で採用した定理の証明まで公開しない。
        mode = published.fetch("visibility")
        mode = "axiom" if mode == "full" && published["kind"] == "axiom" && selected["kind"] == "theorem"
        merged["visibility"] = mode
      end
      merged["exportedAlternative"] = alternatives.index(published) if published["kind"] == "theorem" && published != selected
      target_levels = selected.fetch("levels")
      merged["publicType"] = conflicts.type_for_replay(published, target_levels) unless published.equal?(selected)
      merged["internalType"] = conflicts.type_for_replay(internal, target_levels) unless internal.equal?(selected)
      merged
    end
  end

  DEFAULT_STEPS = 150_000
  REPLAY_RECORD_VERSION = 2

  # Stable, 1-based root partitions. Dependencies are not partitioned: run(roots:)
  # follows and checks their complete transitive closure for every shard.
  def self.root_shard(names, index, count)
    raise ArgumentError, "expected positive shard count" unless count.is_a?(Integer) && count.positive?
    raise ArgumentError, "shard index must be between 1 and shard count" unless index.is_a?(Integer) && index.between?(1, count)

    ordered = names.uniq.sort
    start = (ordered.size * (index - 1)) / count
    finish = (ordered.size * index) / count
    ordered[start...finish] || []
  end

  # Fingerprint the executable checker and replay/export path. A shard set is
  # only comparable when every part was produced by the same checker sources.
  def self.checker_fingerprint
    root = File.expand_path("..", __dir__)
    fixed = %w[tools/module_replay.rb tools/module_export.rb tools/module_nodes.rb
               tools/signature.rb tools/import_conflicts.rb]
    paths = (Dir.glob(File.join(root, "lib", "**", "*.rb")) + fixed.map { |path| File.join(root, path) }).uniq.sort
    digest = Digest::SHA256.new
    paths.each do |path|
      relative = path.delete_prefix(root + File::SEPARATOR).tr("\\", "/")
      digest.update(relative).update("\0").update(File.binread(path)).update("\0")
    end
    digest.hexdigest
  end

  def self.replay_closure_names(entries, roots)
    by_name = entries.to_h { |entry| [entry.fetch("name"), entry] }
    visited = {}
    visit = lambda do |name|
      return if visited[name]
      entry = by_name[name]
      raise "missing declaration in replay closure: #{name}" unless entry
      visited[name] = true
      kind = entry["kind"]
      safety = entry["unsafe"] || entry["partial"]
      members = replay_members(entry, by_name)
      replay_result_names(entry, members).each { |result_name| visited[result_name] = true }
      deps = replay_dependencies(entry, members)
      deps.each { |dep| visit.call(dep) }
    end
    roots.each { |name| visit.call(name) }
    visited.keys.sort
  end

  def self.replay_members(entry, by_name)
    kind = entry["kind"]
    safety = entry["unsafe"] || entry["partial"]
    if kind == "inductive"
      entry.fetch("group").flat_map do |family_name|
        family = by_name.fetch(family_name)
        [family, *family.fetch("ctors").map { |ctor| by_name.fetch(ctor) }]
      end
    elsif safety && kind == "definition"
      entry.fetch("group").map { |member| by_name.fetch(member) }
    else
      [entry]
    end
  end

  def self.replay_result_names(entry, members)
    case entry["kind"]
    when "inductive" then entry.fetch("group")
    when "definition" then (entry["unsafe"] || entry["partial"]) ? members.map { |member| member.fetch("name") } : [entry.fetch("name")]
    else [entry.fetch("name")]
    end
  end

  def self.replay_dependencies(entry, members)
    kind = entry["kind"]
    safety = entry["unsafe"] || entry["partial"]
    deps = members.flat_map { |member| member.fetch("deps") }.uniq
    deps -= members.map { |member| member["name"] } if kind == "inductive" || (safety && kind == "definition")
    deps |= entry.fetch("group") if %w[constructor recursor].include?(kind)
    # Quot 自身の型には Eq が現れないが、四宣言の一括登録には必要。
    deps |= ["Eq"] if kind == "quotient"
    deps
  end

  # Shard results use the same status/detail tuples as #replay and
  # #install_restricted. Validate the tuple for its declaration kind instead
  # of accepting a globally valid status on every name.
  def self.expected_shard_outcome(entry)
    kind = entry.fetch("kind")
    unsafe = entry["unsafe"]
    partial = entry["partial"]
    safety = unsafe ? "unsafe" : (partial ? "partial" : nil)

    case kind
    when "axiom"
      raise "unsupported axiom safety: #{entry.fetch('name')}" if partial && !unsafe
      unsafe ? ["assumed", "unsafe"] : ["assumed"]
    when "definition"
      safety ? ["checked", safety] : ["checked"]
    when "opaque"
      raise "unsupported opaque safety: #{entry.fetch('name')}" if partial && !unsafe
      unsafe ? ["checked", "unsafe"] : ["checked"]
    when "theorem"
      raise "unsupported theorem safety: #{entry.fetch('name')}" if unsafe || partial
      ["checked"]
    when "inductive"
      ["checked"]
    when "constructor", "recursor"
      ["generated"]
    when "quotient"
      ["primitive"]
    else
      raise "unsupported shard declaration kind for #{entry.fetch('name')}: #{kind.inspect}"
    end
  end

  def self.validate_shard_outcome!(entry, result)
    expected = expected_shard_outcome(entry)
    return true if result == expected
    # Replay returns safety markers as Symbols; JSON files encode the same
    # markers as Strings. Accept precisely those two representations.
    safety_symbols = %w[unsafe partial]
    return true if expected.length == 2 && safety_symbols.include?(expected[1]) &&
                   result == [expected.first, expected.last.to_sym]

    raise "shard outcome mismatch for #{entry.fetch('name')}: expected #{expected.inspect}, got #{result.inspect}"
  end

  def self.validate_replay_outcome!(entry, result, allow_failures: false)
    if allow_failures && result.is_a?(Array)
      case result.first
      when "failed"
        return true if result.length == 2 && result[1].is_a?(String)
      when "blocked"
        dependency_statuses = %w[failed blocked cycle missing]
        return true if result.length == 3 && result[1].is_a?(String) && !result[1].empty? &&
                       dependency_statuses.include?(result[2])
      end
    end
    validate_shard_outcome!(entry, result)
  end

  def self.validate_replay_results!(results, entries, allow_failures: false)
    raise "replay results must be a hash" unless results.is_a?(Hash)

    by_name = entries.to_h { |entry| [entry.fetch("name"), entry] }
    results.each do |name, result|
      entry = by_name[name]
      raise "replay result contains unknown declaration: #{name}" unless entry
      validate_replay_outcome!(entry, result, allow_failures: allow_failures)
    end
    true
  end

  # Strictly verify that coverage records are a complete, non-overlapping set
  # of root partitions for one export and one checker configuration.
  def self.audit_shard_records(paths, export_path:, target:)
    raise ArgumentError, "provide coverage records" if paths.empty?
    rows = read_existing_export(export_path, target: target)
    entries = merge_modules(rows)
    names = entries.map { |entry| entry.fetch("name") }.sort
    export_digest = Digest::SHA256.file(export_path).hexdigest
    checker = checker_fingerprint
    toolchain = File.read("lean-toolchain", encoding: "UTF-8").strip
    records = paths.map do |path|
      record = JSON.parse(File.read(path, encoding: "UTF-8"))
      raise "unsupported shard record version: #{path}" unless record["recordVersion"] == REPLAY_RECORD_VERSION
      raise "shard target mismatch: #{path}" unless record["target"] == target
      raise "shard export digest mismatch: #{path}" unless record["exportSha256"] == export_digest
      raise "shard checker fingerprint mismatch: #{path}" unless record["checkerFingerprint"] == checker
      raise "shard Lean toolchain mismatch: #{path}" unless record["leanToolchain"] == toolchain
      raise "invalid shard step limit: #{path}" unless record["stepLimit"].is_a?(Integer) && record["stepLimit"].positive?
      partition = record.fetch("partition")
      raise "unsupported shard scheme: #{path}" unless partition["scheme"] == "sorted-name-balanced-v1"
      coverage = record.fetch("coverage")
      raise "shard root count mismatch: #{path}" unless coverage["totalRoots"] == names.size
      raise "shard record claims full replay: #{path}" unless coverage["complete"] == false
      raise "shard is not complete: #{path}" unless coverage["partitionComplete"] == true && coverage["dependencyClosureChecked"] == true
      raise "shard has invalid outcomes: #{path}" unless coverage["invalidOutcomes"] == []
      index = partition.fetch("index")
      count = partition.fetch("count")
      raise "invalid shard partition: #{path}" unless index.is_a?(Integer) && count.is_a?(Integer) && count.positive? && index.between?(1, count)
      result_name = record.fetch("resultFile")
      raise "invalid shard result path: #{path}" unless File.basename(result_name) == result_name
      result_path = File.join(File.dirname(File.expand_path(path)), result_name)
      raise "missing shard result: #{result_path}" unless File.file?(result_path) && !File.symlink?(result_path)
      raise "shard result digest mismatch: #{result_path}" unless Digest::SHA256.file(result_path).hexdigest == record["resultSha256"]
      results = JSON.parse(File.read(result_path, encoding: "UTF-8"))
      raise "invalid shard result: #{result_path}" unless results.is_a?(Hash)
      expected_roots = root_shard(names, index, count)
      raise "shard root range mismatch: #{path}" unless coverage["shardRoots"] == expected_roots.size && coverage["checkedRoots"] == expected_roots
      raise "shard result omits a root: #{path}" unless expected_roots.all? { |name| results.key?(name) }
      expected_closure = replay_closure_names(entries, expected_roots)
      raise "shard dependency closure mismatch: #{path}" unless results.keys.sort == expected_closure
      validate_replay_results!(results, entries)
      [record, results, expected_roots]
    end

    counts = records.map { |record, _, _| record.fetch("partition").fetch("count") }.uniq
    steps = records.map { |record, _, _| record.fetch("stepLimit") }.uniq
    raise "shard partition counts differ" unless counts.size == 1
    raise "shard step limits differ" unless steps.size == 1
    count = counts.first
    indices = records.map { |record, _, _| record.fetch("partition").fetch("index") }
    raise "duplicate shard partition" unless indices.uniq.size == indices.size
    raise "incomplete shard set" unless indices.sort == (1..count).to_a && records.size == count

    outcomes = {}
    records.each do |_, results, _|
      results.each do |name, result|
        raise "result contains unknown declaration: #{name}" unless names.include?(name)
        previous = outcomes[name]
        raise "inconsistent overlapping outcome: #{name}" if previous && previous != result
        outcomes[name] = result
      end
    end
    roots = records.flat_map { |_, _, expected| expected }
    raise "root coverage mismatch" unless roots.sort == names && roots.uniq.size == names.size
    {
      "recordVersion" => REPLAY_RECORD_VERSION,
      "target" => target,
      "exportSha256" => export_digest,
      "checkerFingerprint" => checker,
      "leanToolchain" => toolchain,
      "stepLimit" => steps.first,
      "partitionCount" => count,
      "rootCoverageComplete" => true,
      "rootCount" => names.size,
      "fullMonolithicChecks" => {
        "performed" => false,
        "ruleAudit" => false,
        "originAudit" => false,
        "visibilityAudit" => false
      }
    }
  end

  attr_reader :checker

  # 検査に使った本体を保存したまま、利用側のカーネル環境を組み立てる。
  def imported_environment
    access = checker.constant_names.to_h { |name| [name, @entries.fetch(name).fetch("internal")] }
    checker.extend_environment { |branch| branch.send(:restrict_imports, access, @import_header) }
  end

  # 宣言の検査を終えてから、実際の公開用検索窓口を通して照合する。
  def verify_exports
    imported = @entries.values.all? { |entry| entry.key?("internal") } ? imported_environment : checker
    verify_view(imported, "internal") unless imported.equal?(checker)
    verify_imported_origins(imported) if @import_header
    verify_view(imported.async_environment(module_mode: true).set_exporting(true), "visibility")
    @entries.values.map { |entry| entry.fetch("visibility") }.tally
  end

  private def verify_imported_origins(imported)
    @entries.each do |name, entry|
      expected = entry.fetch("importedOrigin")
      raise "wrong imported module for #{name}" unless imported.module_index_for(name) == expected
    end
    @import_header.expected_extras.each do |name, expected|
      raise "wrong imported auxiliary module for #{name}" unless imported.module_index_for(name) == expected
    end
  end

  private def verify_view(view, field)
    @entries.each do |name, entry|
      visibility = entry.fetch(field)
      visible = visibility != "hidden"
      raise "wrong #{field} membership: #{name}" unless view.contains_constant?(name) == visible
      info = view.find_constant(name)
      case visibility
      when "hidden"
        raise "private declaration exposed: #{name}" if info
      when "full"
        expected = checker.find_constant(name)
        expected.type = entry.fetch("publicType", expected.type) if field == "visibility"
        if field == "visibility" && entry.key?("exportedAlternative")
          candidate = entry.fetch("alternatives").fetch(entry.fetch("exportedAlternative"))
          expected.value = signature(candidate).proof
        end
        raise "changed #{field} declaration: #{name}" unless info == expected
      when "axiom", "unsafe_axiom"
        original = checker.find_constant(name)
        expected_type = entry.fetch(field == "visibility" ? "publicType" : "internalType", original.type)
        safety = visibility == "unsafe_axiom" ? :unsafe : :safe
        unless info.kind == :axiom && info.safety == safety && info.value.nil? &&
               info.type == expected_type && info.levels == original.levels
          raise "wrong #{field} axiom: #{name}"
        end
      end
    end
  end

  def self.from_export(rows, **options)
    options = rows.environment_options.merge(options) if rows.is_a?(ModuleExport)
    new(merge_modules(rows), **options)
  end

  # 既存 artifact は検査専用で開く。ヘッダーの digest と宣言数は
  # ModuleExport.read が確認し、target がその export の header にあることも要求する。
  def self.read_existing_export(path, target:)
    raise ArgumentError, "expected one Init, Std or Lean module" unless TARGET.match?(target)
    source = File.expand_path(path)
    raise ArgumentError, "export file does not exist: #{source}" unless File.file?(source)

    rows = ModuleExport.read(source)
    raise "target is absent from export module list: #{target}" unless rows.module_names.include?(target)
    raise "target is absent from export ROOTS: #{target}" unless rows.root_modules.include?(target)
    rows
  end

  # 出力先はこの checkout の中に固定する。既存ディレクトリへの symlink 経由で
  # 別 checkout に書き込まないよう、最後に存在する親も realpath で確かめる。
  def self.local_replay_output(target, source:, output_root: nil)
    root = File.realpath(File.expand_path("..", __dir__))
    base = output_root ? File.expand_path(output_root, root) : File.join(root, "tmp", "replay-existing")
    output = File.expand_path(target, base)
    within = ->(path) { path == root || path.start_with?(root + File::SEPARATOR) }
    raise "replay output escapes this checkout" unless within.call(output)
    if output_root
      tmp_root = File.join(root, "tmp")
      raise "explicit replay output root must be within tmp" unless output_root_within_tmp?(base, tmp_root)
      raise "explicit replay output root must be a fresh empty directory" unless Dir.exist?(base) && !File.symlink?(base) && Dir.empty?(base)
      raise "explicit replay output already exists; refusing stale/conflicting artifacts" if File.exist?(output) || File.symlink?(output)
    end

    ancestor = output
    ancestor = File.dirname(ancestor) until File.exist?(ancestor) || File.symlink?(ancestor)
    raise "replay output parent escapes this checkout" unless within.call(File.realpath(ancestor))
    raise "replay output directory escapes this checkout" if File.exist?(output) && !within.call(File.realpath(output))
    output_real = File.exist?(output) ? File.realpath(output) : output
    source_real = File.realpath(source)
    if source_real == output_real || source_real.start_with?(output_real + File::SEPARATOR)
      raise "replay output would contain the source export"
    end
    output
  end

  def self.output_root_within_tmp?(path, tmp_root)
    expanded = File.expand_path(path)
    return false unless expanded.start_with?(tmp_root + File::SEPARATOR)
    ancestor = expanded
    ancestor = File.dirname(ancestor) until File.exist?(ancestor) || File.symlink?(ancestor)
    File.realpath(ancestor).start_with?(File.realpath(tmp_root) + File::SEPARATOR)
  rescue SystemCallError
    false
  end
  private_class_method :output_root_within_tmp?

  # --only-file is a UTF-8, one-declaration-name-per-line input. Keep every
  # name byte-for-byte after newline removal so quotes and Unicode survive argv.
  def self.read_only_roots(path)
    source = File.expand_path(path)
    raise ArgumentError, "--only-file does not exist: #{source}" unless File.file?(source)

    contents = File.binread(source).force_encoding(Encoding::UTF_8)
    raise ArgumentError, "--only-file must be valid UTF-8: #{source}" unless contents.valid_encoding?
    raise ArgumentError, "--only-file is empty: #{source}" if contents.empty?
    raise ArgumentError, "--only-file must not start with a UTF-8 BOM: #{source}" if contents.start_with?("\uFEFF")

    roots = contents.lines(chomp: true)
    raise ArgumentError, "--only-file contains no declaration names: #{source}" if roots.empty?
    raise ArgumentError, "--only-file contains a blank line: #{source}" if roots.any? { |name| name.strip.empty? }
    raise ArgumentError, "--only-file contains duplicate declaration names: #{source}" unless roots.uniq.size == roots.size

    roots
  end

  def self.validate_replay_output_file(path)
    raise "refusing symlink replay output: #{path}" if File.symlink?(path)
    raise "replay output is not a regular file: #{path}" if File.exist?(path) && !File.file?(path)
  end

  def self.checked_environment(rows, roots:, allowed_axioms: [], **options)
    from_export(rows, **options).checked_branch(roots: roots, allowed_axioms: allowed_axioms).checker
  end

  # 同じ出力の別の宣言を調べる。既存の検査結果を引き継ぎ、新しい宣言は
  # 子の環境にだけ登録する。公理の許可は親から継承した依存先も含めて確認する。
  def checked_branch(roots:, allowed_axioms: [], &progress)
    branch = dup
    results = branch.run(roots: roots, compare_metadata: true, &progress)
    results.each do |name, (status, detail)|
      case status
      when "checked", "generated", "primitive" then next
      when "assumed"
        raise "unexpected axiom: #{name}" unless allowed_axioms.include?(name)
      else
        raise "#{name}: #{status} #{detail}"
      end
    end
    branch
  end

  private def initialize_copy(source)
    super
    @checker = source.checker.dup
    @results = @results.dup
    @atoms = @atoms.dup
    @active = {}
    @files = @progress = nil
  end

  # 計算規則の右辺は Signature が比較する。ここでは宣言全体の付加情報を照合する。
  def verify_metadata(entry)
    name = entry.fetch("name")
    info = checker.constant_info(name)
    safety = entry.fetch("unsafe") ? :unsafe : (entry.fetch("partial") ? :partial : :safe)
    raise "wrong safety: #{name}" unless info.safety == safety
    raise "wrong declaration kind: #{name}" unless info.kind.to_s == entry.fetch("kind")
    expected_levels = entry.fetch("levels")
    actual_levels = info.levels.map(&:to_s)
    raise "wrong level parameter names: #{name}" unless actual_levels == expected_levels

    expected = entry.fetch("details").dup
    expected["all"] = entry.fetch("group") if %i[definition theorem opaque inductive recursor].include?(info.kind)
    expected["hint"] = entry.fetch("hint") if info.kind == :definition
    actual = info.details.except(:rules).transform_keys(&:to_s)
    actual.transform_values! { |value| value.is_a?(Symbol) ? value.to_s : value }
    raise "metadata mismatch: #{name} Lean #{expected.inspect} Ruby #{actual.inspect}" unless expected == actual
  end

  def initialize(entries, steps: DEFAULT_STEPS, module_names: [], origins: {}, extra_origins: {}, import_header: nil,
                 nat_max_bytes: MiniLean::NatSize.configured_bytes, preserve_levels: true, module_imports: {}, extensions: [])
    raise ArgumentError, "expected a positive step limit" unless steps.is_a?(Integer) && steps.positive?
    @steps = steps
    @preserve_levels = preserve_levels
    @atoms = {}
    @entries = entries.to_h { |e| [e.fetch("name"), e] }
    raise "duplicate declaration" unless @entries.size == entries.size
    @origins = origins
    @import_header = import_header
    @checker = MiniLean::Checker.new(lean_nat: true, module_names: module_names, module_imports: module_imports,
                                     nat_max_bytes: nat_max_bytes, extensions: extensions)
    extra_origins.each { |name, index| @checker.record_extra_origin(name, index) }
    @results = {}
    @active = {}
  end

  def run(roots: @entries.keys, compare_metadata: false)
    @files = {}
    @reported_progress = {}
    roots.each { |name| @entries.fetch(name) }
    @progress = block_given? ? proc { |*args| yield(*args) } : nil
    roots.sort.each { |name| visit(name) }
    @results.each do |name, (status, _)|
      next unless %w[checked assumed generated primitive].include?(status)
      verify_metadata(@entries.fetch(name)) if compare_metadata
    end
    # 帰納型を登録すると、依存先として訪れていない構成子や再帰子も生成される。
    @origins.each do |name, index|
      next unless @checker.contains_constant?(name)
      visibility = @entries.fetch(name).fetch("visibility", "full")
      entry = @entries.fetch(name)
      @checker.record_module_origin(name, index, visibility: visibility.to_sym,
                                    public_type: entry["publicType"], internal_type: entry["internalType"])
      expected = @entries.fetch(name)["origin"]
      raise "module mismatch: #{name}" if expected && @checker.module_index_for(name) != expected
    end
    @results
  ensure
    @files.each_value(&:close)
    @files = nil
  end

  # 部分検査では依存先を訪れて初めて対象が分かる。全宣言数を分母にしない。
  def run_logged(path, target, roots: nil)
    selection = roots ? { roots: roots } : {}
    results = nil
    File.open(path, "w") do |log|
      log.sync = true
      results = run(**selection, compare_metadata: true) do |done, total, name, result|
        log.puts JSON.generate([name, *result])
        count = roots ? "#{done} visited" : "#{done}/#{total}"
        warn "#{target} #{count}" if (done % 100).zero?
        warn "failed #{name} #{result.last[0, 80]}" if result.first == "failed"
      end
    end
    results
  end

  private

  def signature(entry)
    nodes = entry["nodes"]
    nodes = nodes.read_from(@files) if @files && nodes.is_a?(ModuleNodes)
    Signature.new(entry["name"], entry["type"], entry["levels"], entry["body"],
                  nodes: nodes, atoms: @atoms, preserve_levels: @preserve_levels)
  end

  def visit(name)
    return @results[name].first if @results.key?(name)
    return "cycle" if @active[name]
    return "missing" unless @entries.key?(name)

    @active[name] = true
    begin
      entry = @entries.fetch(name)
      @results[name] = replay(entry)
    rescue MiniLean::Error, SystemStackError, RuntimeError => e
      @results[name] = ["failed", e.message[0, 300]]
    ensure
      @active.delete(name)
    end
    result = @results.fetch(name)
    report_progress(name, result)
    result.first
  end

  def replay(entry)
    kind = entry["kind"]
    safety = entry["unsafe"] ? :unsafe : (:partial if entry["partial"])
    members = ModuleReplay.replay_members(entry, @entries)
    deps = ModuleReplay.replay_dependencies(entry, members)
    deps.each do |dep|
      status = visit(dep)
      return ["blocked", dep, status] unless %w[checked assumed generated primitive].include?(status)
    end

    @checker.with_limits(max_heartbeats: @steps) do
      case kind
      when "inductive"
        install_family(entry)
      when "constructor", "recursor"
        sig = signature(entry)
        @checker.verify_signature(sig.name, sig.params, sig.type, unsafe: entry["unsafe"])
        sig.compare_rules(@checker, entry.fetch("rules"), exact_binders: true) if kind == "recursor"
        ["generated"]
      when "quotient"
        @checker.install_quotient(include_sound: false)
        signature(entry).compare(@checker, exact_binders: true)
        ["primitive"]
      else
        return install_restricted(entry, members, safety) if safety
        install_value(entry)
      end
    end
  end

  def install_restricted(entry, members, safety)
    sig = signature(entry)
    if entry["kind"] == "definition"
      raise "invalid group" unless members.include?(entry)
      definitions = members.map do |row|
        member = signature(row)
        raise "invalid member" unless row[safety.to_s] && member.params == sig.params && member.proof
        [member.name, [member.type, member.proof, hint(row), row["group"]]]
      end
      @checker.mutual(definitions, levels: sig.params, safety: safety)
      members.each { |row| record_outcome(row["name"], ["checked", safety]) }
    else
      raise "unsupported safety" unless safety == :unsafe && %w[axiom opaque].include?(entry["kind"])
      raise "missing body" unless sig.proof || entry["kind"] == "axiom"
      if entry["kind"] == "axiom"
        @checker.unsafe_axiom(sig.name, sig.params, sig.type)
      else
        @checker.unsafe_opaque(sig.name, sig.params, sig.type, sig.proof, all: entry["group"])
      end
    end
    [entry["kind"] == "axiom" ? "assumed" : "checked", safety]
  end

  def hint(entry)
    value = entry["hint"]
    value.is_a?(String) ? value.to_sym : value
  end

  def install_family(entry)
    group = entry["group"].to_h do |name|
      row = @entries.fetch(name)
      cases = row["ctors"].to_h { |ctor| [ctor, signature(@entries.fetch(ctor)).type] }
      [name, [signature(row).type, cases]]
    end
    @checker.inductive(group, parameters: entry["params"], levels: signature(entry).params,
                       unsafe: entry["unsafe"])
    group.each_key { |name| record_outcome(name, ["checked"]) }
    ["checked"]
  end

  def record_outcome(name, outcome)
    @results[name] = outcome
    report_progress(name, outcome)
  end

  def report_progress(name, outcome)
    return if @reported_progress&.key?(name)

    @reported_progress[name] = true if @reported_progress
    @progress&.call(@results.size, @entries.size, name, outcome)
  end

  def install_value(entry)
    sig = signature(entry)
    kind = entry["kind"]
    raise "unknown declaration" unless %w[definition opaque theorem axiom].include?(kind)
    raise "missing body" unless sig.proof || kind == "axiom"
    if kind == "theorem"
      alternatives = entry.fetch("alternatives", []).map do |row|
        other = signature(row)
        unless MiniLean::ComparisonCache.new.alpha_equal?(sig.type, other.type)
          raise "conflicting theorem type"
        end
        other.proof
      end
      @checker.theorem(sig.name, sig.type, sig.proof, levels: sig.params,
                       alternatives: alternatives, exported_alternative: entry["exportedAlternative"],
                       all: entry["group"])
    else
      @checker.polymorphic(sig.name, sig.params, sig.type, sig.proof,
                           opaque: kind != "definition", hint: hint(entry), all: entry["group"])
    end
    [kind == "axiom" ? "assumed" : "checked"]
  end
end

def ModuleReplay.export(target, imports: nil, directory: nil)
  raise ArgumentError unless ModuleReplay::TARGET.match?(target)
  directory ||= "tmp/#{target}"
  FileUtils.mkdir_p(directory)
  parts = %w[Export TermTable ModuleEntry Module].map { |file| File.read("tools/#{file}.lean", encoding: "UTF-8") }
  script = "#{directory}/Module.lean"
  path = "#{directory}/modules.jsonl"
  roots = imports&.map do |name, public_edge, all_edge, meta_edge|
    raise ArgumentError unless ModuleReplay::TARGET.match?(name)
    [name, [public_edge, [all_edge, meta_edge || false]]]
  end
  env = { "REPLAY_MODULE" => target, "REPLAY_IMPORTS" => roots && JSON.generate(roots),
          "REPLAY_OUTPUT" => File.expand_path(path) }
  modules = ["Lean.CoreM", target, *roots&.map(&:first)].uniq
  File.write(script, (modules.map { |name| "import #{name}" } + parts).join("\n"), encoding: "UTF-8")
  out, status = Open3.capture2e(env, "lean", script)
  abort out unless status.success?
  rows = ModuleNodes.read_rows(path)
  abort "incomplete export" unless out.lines.map(&:strip).include?("EXPORTED #{rows.size}") && rows.any?
  exported = ModuleExport.new(rows, out)
  ModuleExport.save_header(path, out)
  [exported, out]
end

if $PROGRAM_NAME == __FILE__
  Dir.chdir(File.expand_path("..", __dir__))
  require "optparse"
  steps = ModuleReplay::DEFAULT_STEPS
  steps_supplied = false
  roots = []
  only_file = nil
  root_shard = nil
  from_export = nil
  output_root = nil
  all = false
  variants = negative = inductives = false
  OptionParser.new do |options|
    options.on("--steps=N", Integer) { |n| steps = n; steps_supplied = true }
    options.on("--only=NAME", String) { |name| roots << name }
    options.on("--only-file=PATH", String) { |path| only_file = path }
    options.on("--root-shard=INDEX/COUNT", String, "Replay one deterministic root partition") do |value|
      match = /\A([1-9][0-9]*)\/([1-9][0-9]*)\z/.match(value)
      raise OptionParser::InvalidArgument, value unless match
      root_shard = match.captures.map(&:to_i)
    end
    options.on("--from-export=PATH", String) { |path| from_export = path }
    options.on("--output-root=PATH", String) { |path| output_root = path }
    options.on("--all") { all = true }
    options.on("--variants") { variants = true }
    options.on("--inductives") { inductives = true }
    options.on("--negative") { negative = true }
  end.parse!
  abort "expected positive --steps" unless steps.positive?
  abort "choose one mode" if [negative, variants, inductives, !roots.empty?, !only_file.nil?, !root_shard.nil?, all].count(true) > 1
  if only_file
    begin
      roots = ModuleReplay.read_only_roots(only_file)
    rescue ArgumentError, SystemCallError => e
      abort e.message
    end
  end
  abort "duplicate selected roots" unless roots.uniq.size == roots.size
  targets = ARGV
  if from_export
    abort "--from-export requires an explicit module target" unless targets.size == 1
    abort "--from-export requires --only=NAME, --only-file=PATH, --root-shard=I/N or --all" if roots.empty? && !root_shard && !all
    abort "--from-export requires an explicit --steps=N" unless steps_supplied
  elsif all
    abort "--all requires --from-export"
  elsif root_shard
    abort "--root-shard requires --from-export"
  end
  abort "--output-root requires --from-export" if output_root && !from_export
  target = targets.first || "Init.Prelude"
  abort "expected one Init, Std or Lean module" unless targets.size <= 1 && ModuleReplay::TARGET.match?(target)
  if from_export
    source = File.expand_path(from_export)
    directory = ModuleReplay.local_replay_output(target, source: source, output_root: output_root)
    rows = ModuleReplay.read_existing_export(source, target: target)
    puts "SOURCE #{source} (read only)"
    puts "OUTPUT #{directory}"
  else
    directory = "tmp/#{target}"
    rows, = ModuleReplay.export(target)
  end
  warn "Ruby step limit per declaration: #{steps}"
  entries = ModuleReplay.merge_modules(rows)
  options = rows.environment_options.merge(steps: steps)
  origins = rows.origins
  extras = rows.extras
  extra_origins = rows.extra_origins
  entries.each do |entry|
    name = entry.fetch("name")
    next if extra_origins.key?(name) # 二つの表にある名前の優先順位は登録後に照合する。
    abort "module mismatch: #{name}" unless origins.fetch(name) == entry.fetch("origin")
  end
  if inductives
    # 型から再帰子への依存はないため、生成物も明示的に検査対象に加える。
    families = entries.group_by { |entry| entry.fetch("kind") }
    %w[inductive constructor recursor].each do |kind|
      members = families.fetch(kind, [])
      puts "#{kind} #{members.size}"
      roots.concat(members.map { |entry| entry.fetch("name") })
    end
    abort "no inductive declarations" if roots.empty?
  end
  if roots.any?
    unknown = roots - entries.map { |entry| entry.fetch("name") }
    abort "unknown declarations: #{unknown.join(', ')}" if unknown.any?
    replay = ModuleReplay.new(entries, **options)
    if from_export
      FileUtils.mkdir_p(directory)
      ModuleReplay.validate_replay_output_file(File.join(directory, "selected-progress.jsonl"))
      ModuleReplay.validate_replay_output_file(File.join(directory, "selected.json"))
    end
    results = replay.run_logged("#{directory}/selected-progress.jsonl", target, roots: roots)
    File.write("#{directory}/selected.json", JSON.pretty_generate(results.sort.to_h))
    missing_roots = roots - results.keys
    abort "incomplete selected roots: #{missing_roots.join(', ')}" unless missing_roots.empty?
    begin
      ModuleReplay.validate_replay_results!(results, entries, allow_failures: true)
    rescue RuntimeError => error
      abort "invalid replay outcome: #{error.message}"
    end
    puts "PARTIAL #{roots.size} selected declarations and dependencies"
    p results.values.map(&:first).tally
    results.each do |name, (status, *detail)|
      puts "OUTCOME #{name} #{status} #{detail.join(' ')}" if %w[failed blocked].include?(status)
    end
    abort "selection failed; see #{directory}/selected.json" if results.values.any? { |status,| %w[failed blocked].include?(status) }
    exit 0
  end

  if root_shard
    shard_index, shard_count = root_shard
    roots = ModuleReplay.root_shard(entries.map { |entry| entry.fetch("name") }, shard_index, shard_count)
    abort "root shard is empty" if roots.empty?
    FileUtils.mkdir_p(directory)
    stem = format("selected-shard-%04d-of-%04d", shard_index, shard_count)
    result_path = File.join(directory, "#{stem}.json")
    metadata_path = File.join(directory, "#{stem}.coverage.json")
    progress_path = File.join(directory, "#{stem}-progress.jsonl")
    [result_path, metadata_path, progress_path].each { |path| ModuleReplay.validate_replay_output_file(path) }
    results = ModuleReplay.new(entries, **options).run_logged(progress_path, target, roots: roots)
    File.write(result_path, JSON.pretty_generate(results.sort.to_h))
    begin
      ModuleReplay.validate_replay_results!(results, entries, allow_failures: true)
    rescue RuntimeError => error
      abort "invalid replay outcome: #{error.message}"
    end
    accepted = %w[checked generated primitive assumed]
    root_results_ok = roots.all? { |name| results.key?(name) && accepted.include?(results.fetch(name).first) }
    closure_ok = results.values.all? { |result| accepted.include?(result.first) }
    metadata = {
      "recordVersion" => ModuleReplay::REPLAY_RECORD_VERSION,
      "target" => target,
      "exportSha256" => Digest::SHA256.file(source).hexdigest,
      "resultFile" => File.basename(result_path),
      "resultSha256" => Digest::SHA256.file(result_path).hexdigest,
      "checkerFingerprint" => ModuleReplay.checker_fingerprint,
      "leanToolchain" => File.read("lean-toolchain", encoding: "UTF-8").strip,
      "stepLimit" => steps,
      "partition" => { "index" => shard_index, "count" => shard_count, "scheme" => "sorted-name-balanced-v1" },
      "coverage" => { "totalRoots" => entries.size, "shardRoots" => roots.size,
                      "checkedRoots" => roots.select { |name| results.key?(name) && accepted.include?(results.fetch(name).first) },
                      "dependencyClosureChecked" => closure_ok,
                      "partitionComplete" => root_results_ok && closure_ok,
                      "complete" => false,
                      "invalidOutcomes" => results.filter_map { |name, result| name unless accepted.include?(result.first) } }
    }
    File.write(metadata_path, JSON.pretty_generate(metadata))
    puts "PARTITION #{shard_index}/#{shard_count} #{roots.size}/#{entries.size} roots; dependency closures checked"
    puts "COVERAGE incomplete (this partition alone is not a complete replay)"
    p results.values.map(&:first).tally
    abort "selection failed; see #{result_path}" if results.values.any? { |status,| %w[failed blocked].include?(status) }
    exit 0
  end

  if variants
    roots = entries.select { |e| e.key?("alternatives") }.map { |e| e.fetch("name") }
    abort "no alternative proofs" if roots.empty?
    results = ModuleReplay.new(entries, **options).run(roots: roots, compare_metadata: true)
    File.write("#{directory}/variants.json", JSON.pretty_generate(results.sort.to_h))
    puts "PARTIAL #{roots.size} theorems and dependencies"
    p results.values.map(&:first).tally
    abort "variant rejected" unless roots.all? { |n| results.fetch(n).first == "checked" }
    exit 0
  end

  replay = ModuleReplay.new(entries, **options)
  if from_export
    FileUtils.mkdir_p(directory)
    ModuleReplay.validate_replay_output_file(File.join(directory, "progress.jsonl"))
    ModuleReplay.validate_replay_output_file(File.join(directory, "replay.json"))
    puts "ALL #{entries.size} exported declarations"
  end
  results = replay.run_logged("#{directory}/progress.jsonl", target)
  File.write("#{directory}/replay.json", JSON.pretty_generate(results.sort.to_h))
  results.each do |name, (status, *detail)|
    puts "OUTCOME #{name} #{status} #{detail.join(' ')}" unless %w[checked assumed generated primitive].include?(status)
  end
  expected_names = entries.map { |entry| entry.fetch("name") }.sort
  unless results.keys.sort == expected_names
    missing = expected_names - results.keys
    unexpected = results.keys - expected_names
    abort "incomplete replay names: missing #{missing.first(10).join(', ')}; unexpected #{unexpected.first(10).join(', ')}"
  end
  begin
    ModuleReplay.validate_replay_results!(results, entries, allow_failures: true)
  rescue RuntimeError => error
    abort "invalid replay outcome: #{error.message}"
  end
  invalid = results.select { |_, (status, _)| !%w[checked assumed generated primitive].include?(status) }
  unless invalid.empty?
    detail = invalid.first(10).map { |name, (status, why)| "#{name}: #{status} #{why}" }.join("; ")
    abort "incomplete replay outcomes: #{detail}"
  end
  counts = results.values.map(&:first).tally
  p counts
  recursors = entries.select { |entry| entry["kind"] == "recursor" && results.fetch(entry["name"]).first == "generated" }
  puts "RULES #{recursors.size} recursors, #{recursors.sum { |entry| entry.fetch('rules').size }} rules"
  # 証明が公理に置き換わっても件数だけでは気づけない。公理名も固定する。
  axioms = results.select { |_, result| result.first == "assumed" }.keys.sort
  expected = %w[Classical.choice Quot.lcInv Quot.sound isScalarObj lcAny lcCast
                lcErased lcProof lcUnreachable lcVoid sorryAx]
  expected << "propext" if rows.any? { |source, _| source == "Init.Core" }
  abort "unexpected axioms" unless axioms == expected.sort
  totals = {
    "Init" => [67950, 1456, 4, 12],
    "Init.Prelude" => [2051, 285, 4, 11],
    "Init.Core" => [4040, 437, 4, 12],
    "Init.Data.Nat.Basic" => [4931, 439, 4, 12],
    "Init.Data.List.Basic" => [5706, 477, 4, 12],
    "Init.Data.List.Lemmas" => [12959, 658, 4, 12],
    "Init.Data.Array.Lemmas" => [20928, 690, 4, 12],
    "Init.Data.String.Basic" => [33734, 762, 4, 12]
  }
  abort "replay failed" if counts.key?("failed") || counts.key?("blocked")
  entries.each do |entry|
    name = entry.fetch("name")
    abort "missing module for #{name}" unless replay.checker.module_index_for(name) == entry.fetch("origin")
  end
  puts "ORIGINS #{entries.size} declarations in #{origins.values.uniq.size} modules"
  puts "VISIBILITY #{replay.verify_exports}"
  extras.each do |_, name, expected_index, declared|
    abort "wrong auxiliary origin: #{name}" unless replay.checker.module_index_for(name) == expected_index
    next if declared
    begin
      replay.checker.constant_info(name)
      abort "unexpected declaration: #{name}"
    rescue MiniLean::Error => e
      raise unless e.kind == :unknownConstant
    end
  end
  puts "CODEGEN #{extra_origins.size} auxiliary names"
  expected_extras = { "Init.Prelude" => 411, "Init.Core" => 4347 }[target]
  abort "incomplete auxiliary names" if expected_extras && extra_origins.size != expected_extras
  if totals.key?(target)
    abort "unexpected totals" unless counts.values_at("checked", "generated", "primitive", "assumed") == totals[target]
  end

  if negative
    # メモリ上のコピーだけを書き換え、公式ファイルと正常時の記録は残す。
    name = "Nat.mul_pos"
    theorem = entries.find { |e| e["name"] == name && e["kind"] == "theorem" }
    raise "missing theorem" unless theorem
    theorem["body"] = ["sort", 0]
    invalid = ModuleReplay.new(entries, **options).run
    abort "bad proof accepted" unless invalid.fetch(name).first == "failed"
    abort "dependent declaration accepted" unless invalid.value?(["blocked", name, "failed"])
    puts "REJECTED #{name} and blocked its dependents"
  end
end
