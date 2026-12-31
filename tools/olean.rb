# frozen_string_literal: true

require "tmpdir"
require "set"
require "tsort"
require_relative "module_replay"

module MiniLean
  # 通常の .olean とカーネル環境を交換する。import の解決は公式ローダーに任せる。
  module Olean
    module_function

    # initialize 相当の callback は process-local に登録する。OLean の拡張データから
    # Ruby code や callback をロードすることはない。
    def register_extension(name, &factory)
      PersistentEnvExtensionRegistry.register(name, &factory)
    end

    def unregister_extension(name)
      PersistentEnvExtensionRegistry.unregister(name)
    end

    def registered_extensions
      PersistentEnvExtensionRegistry.instantiate
    end

    # ファイル名から作る Lean.Name は、数字だけの成分も文字列になる。
    # 引用内のドットはファイル名の一部で、階層を区切らない。
    def module_parts(name)
      raise ArgumentError, "invalid module name" unless name.is_a?(String) && name.valid_encoding?
      name = name.encode(Encoding::UTF_8)
      parts = name.scan(/«[^»]*»|[^.«»]+/)
      if parts.empty? || parts.join(".") != name
        raise ArgumentError, "invalid module name"
      end
      parts.map do |part|
        text = part.start_with?("«") ? Names.components(part).fetch(0) : part
        validate_module_component(text)
        text
      end
    rescue EncodingError
      raise ArgumentError, "module name cannot be converted to UTF-8"
    end

    # Export.lean の protectName と同じ順序。ファイル名は常に一つの成分。
    def file_module_name(path)
      text = File.basename(path, ".olean").encode(Encoding::UTF_8)
      if text.include?("»") || text.start_with?("~#")
        text = "~#" + text.gsub("%", "%25").gsub("»", "%BB")
      end
      "«#{text}»"
    end

    def validate_module_component(text)
      # Lean.Elab.Import の移植性検査に加えて、パス区切りと相対参照を拒否する。
      reserved = /\A(?:CON|PRN|AUX|NUL|(?:COM|LPT)[1-9¹²³])(?:\.|\z)/i
      if text.empty? || text.match?(/[[:cntrl:]<>:"|?*!\\\/]/) || text.end_with?(".", " ") || reserved.match?(text)
        raise ArgumentError, "invalid module name component: #{text.inspect}"
      end
    end

    def encoded_edges(edges)
      JSON.generate(edges.map { |name, *flags| [module_parts(name), *flags] })
    end

    # ImportGraph と同じ順番。従来の文字列指定は公開する通常の import。
    def import_edges(roots)
      roots.map do |root|
        edge = root.is_a?(String) ? [root, true, false, false] : root
        unless edge.is_a?(Array) && edge.size == 4 && edge.drop(1).all? { |flag| [true, false].include?(flag) }
          raise ArgumentError, "expected [module, public, all, meta]"
        end
        module_parts(edge.first)
        edge
      end
    end

    def write(checker, path, module_name:, imports: [], search_paths: [], exports: nil)
      parts = module_parts(module_name)
      raise ArgumentError, "expected an exports hash" unless exports.nil? || exports.is_a?(Hash)
      edges = import_edges(imports)
      raise ArgumentError, "self import" if edges.any? { |edge| module_parts(edge.first) == parts }
      target = File.expand_path(path)
      Dir.mktmpdir("olean-", File.dirname(target)) do |dir|
        source = File.join(dir, "declarations.jsonl")
        File.binwrite("#{source}.roots", encoded_edges(edges))
        entries = extension_rows(checker, include_imports: imports.empty?)
        File.binwrite("#{source}.entries", JSON.generate(entries))
        expected = imports.empty? ? [] : checker.module_names
        File.binwrite("#{source}.imports", JSON.generate(expected.map { |name| module_parts(name) }))
        declarations = Declarations.new(checker, local_only: !imports.empty?)
        declarations.write_rows(source)
        declarations.write_rows("#{source}.public", exports) if exports
        image = File.join(dir, "checked.olean")
        bridge(dir, "save", source, image, JSON.generate(parts), paths: [File.dirname(target), *search_paths])
        install_parts(image, target, split: !exports.nil?)
      end
      target
    end

    # 同じ記録を読める範囲は exported → server → private の順に広がる。
    def extension_rows(checker, include_imports:)
      levels = PersistentEnvExtension::LEVELS
      rows = levels.to_h { |level| [level, []] }
      checker.persistent_extensions.each do |extension|
        extension.export_entries(checker, include_imports: include_imports).each do |scope, records|
          records.each do |level, value|
            rows.fetch(scope) << JSON.generate([extension.name, level, value])
          end
        end
      end
      rows
    end

    # 共有データの参照先は同じ保存処理で作った組に限られる。
    # 途中で移動に失敗したら、先に退避した旧ファイルをすべて戻す。
    def install_parts(image, target, split:)
      unless split
        if %w[.server .private].any? { |suffix| File.exist?(target + suffix) }
          raise Error, "cannot replace a split module with a single file"
        end
        return File.rename(image, target)
      end
      replace_split_parts(image, target)
    end

    def replace_split_parts(image, target)
      suffixes = [".private", ".server", ""]
      backups = {}
      installed = []
      suffixes.each do |suffix|
        path = target + suffix
        next unless File.file?(path)
        backup = image + suffix + ".previous"
        File.rename(path, backup)
        backups[path] = backup
      end
      suffixes.each do |suffix|
        File.rename(image + suffix, target + suffix)
        installed << suffix
      end
    rescue SystemCallError
      installed.each { |suffix| File.rename(target + suffix, image + suffix) }
      backups.each { |path, backup| File.rename(backup, path) }
      raise
    end

    # readModuleData はネイティブ形式を開く。信頼できるファイルだけを渡すこと。
    def read(path, module_name: nil, search_paths: [], view: :private, extensions: nil, options: {})
      module_name ||= file_module_name(path)
      parts = module_parts(module_name)
      options_json = encode_import_options(options)
      # ファイル自身が一つの直接 import。依存先がないファイルも含む。
      replay_modules(extensions, import_edges([module_name]), options: options) do |dir, target|
        source = File.expand_path(path)
        bridge(dir, "read", source, target, JSON.generate(parts), view.to_s, options_json,
               paths: [File.dirname(source), *search_paths])
      end
    end

    def import_modules(roots, search_paths: [], view: :private, extensions: nil, options: {})
      edges = import_edges(roots)
      options_json = encode_import_options(options)
      replay_modules(extensions, edges, options: options) do |dir, target|
        File.binwrite("#{target}.roots", encoded_edges(edges))
        bridge(dir, "import", target, view.to_s, options_json, paths: search_paths)
      end
    end

    # Lean Options use typed DataValue entries. Ruby scalars map to Bool, String,
    # Nat (nonnegative Integer), or Int (negative Integer); tagged pairs select a type.
    def encode_import_options(options)
      raise ArgumentError, "expected import options keyed by dotted names" unless options.is_a?(Hash)
      encoded = options.to_h do |name, value|
        unless name.is_a?(String) && name.match?(/\A[^.\s]+(?:\.[^.\s]+)*\z/)
          raise ArgumentError, "invalid import option name: #{name.inspect}"
        end
        [name, encode_option_value(value)]
      end
      JSON.generate(encoded)
    end

    def encode_option_value(value)
      type, raw = case value
                  when true, false then ["bool", value]
                  when String then ["string", value]
                  when Integer then [value.negative? ? "int" : "nat", value]
                  when Array
                    if value.size == 2 && %w[bool string nat int name syntax].include?(value[0])
                      [value[0], value[1]]
                    else
                      raise ArgumentError, "expected a typed import option pair"
                    end
                  else
                    raise ArgumentError, "unsupported import option value"
                  end
      valid = case type
              when "bool" then [true, false].include?(raw)
              when "string" then raw.is_a?(String)
              when "name"
                raw.is_a?(String) || (raw.is_a?(Array) && raw.all? { |part| part.is_a?(String) || (part.is_a?(Integer) && part >= 0) })
              when "syntax" then json_value?(raw)
              when "nat" then raw.is_a?(Integer) && raw >= 0
              when "int" then raw.is_a?(Integer)
              end
      raise ArgumentError, "invalid #{type} import option value" unless valid
      [type, raw]
    end

    def round_trip_import_options(options)
      output = Dir.mktmpdir("olean-options-") do |dir|
        bridge(dir, "options-roundtrip", encode_import_options(options), paths: [])
      end
      JSON.parse(output.lines.last)
    end

    def json_value?(value)
      case value
      when nil, true, false, Integer, String then true
      when Float then value.finite?
      when Array then value.all? { |item| json_value?(item) }
      when Hash then value.keys.all?(String) && value.values.all? { |item| json_value?(item) }
      else false
      end
    end

    def decode_module_records(names, records, label:)
      unless records.is_a?(Array) && records.size == names.size
        raise Error, "incomplete #{label} module table"
      end
      names.zip(records).to_h.transform_values { |lines| lines.map { |line| JSON.parse(line) } }
    end

    def replay_modules(extensions, roots, options: {})
      extensions ||= registered_extensions
      Dir.mktmpdir("olean-") do |dir|
        target = File.join(dir, "constants.jsonl")
        yield dir, target
        replay, modules, ir_modules, module_entries_by_level = read_declarations(target, extensions, roots)
        replay.run(compare_metadata: true).each do |name, (status, reason)|
          next if %w[checked assumed generated primitive].include?(status)
          raise Error, "#{name}: #{status} #{reason}"
        end
        # 再検査中にフラグを立てると、本物の quotDecl の登録まで省略してしまう。
        replay.checker.send(:finalize_quotient_import, has_imports: !roots.empty?)
        replay.checker.persistent_extensions.reduce(replay.checker) do |env, extension|
          extension.restore(env, modules, ir_modules: ir_modules,
                            module_entries_by_level: module_entries_by_level, options: options)
        end
      end
    end

    def read_declarations(target, extensions, roots)
      origins = {}
      header = File.open(target, "rb", &:readline)
      data = JSON.parse(header, freeze: true)
      names = data.fetch("names")
      edges = data.fetch("edges")
      raise Error, "incomplete import table" unless edges.size == names.size
      extras = data.fetch("extras")
      # 同名の補助名が複数のモジュールにあれば、先に読み込んだ方を残す。
      extra_origins = {}
      extras.each { |name, index| extra_origins[name] ||= index }
      modules = decode_module_records(names, data.fetch("entries"), label: "default")
      module_entries_by_level = {
        exported: decode_module_records(names, data.fetch("exportedEntries"), label: "exported"),
        server: decode_module_records(names, data.fetch("serverEntries"), label: "server")
      }
      ir_modules = decode_module_records(names, data.fetch("irEntries"), label: "IR")
      # 公開経路だけをたどる。import all は内部で読める範囲だけを広げる。
      dependencies = names.zip(edges).to_h
      # 例として入力の 007 と公式出力の «007» は同じ文字列成分を指す。
      by_parts = names.to_h { |name| [module_parts(name), name] }
      public_roots = roots.filter_map do |name, publish, _, _|
        [by_parts.fetch(module_parts(name)), true, false, false] if publish
      end
      published = ImportGraph.new(dependencies).resolve(public_roots)
      rows = ModuleNodes.read_rows(target, offset: header.bytesize)
      rows.map! do |index, entry|
        origins[entry.fetch("name")] ||= index
        source = names.fetch(index)
        entry["visibility"] = "hidden" unless published[source]&.exported
        [source, entry]
      end
      entries = ModuleReplay.merge_modules(rows)
      replay = ModuleReplay.new(entries, module_names: names, module_imports: dependencies,
                                origins: origins, extra_origins: extra_origins,
                                preserve_levels: true, extensions: extensions)
      [replay, modules, ir_modules, module_entries_by_level]
    end

    def bridge(dir, *args, paths:)
      script = File.join(dir, "Bridge.lean")
      parts = %w[Export TermTable ModuleEntry Olean].map do |file|
        File.read(File.join(__dir__, "#{file}.lean"), encoding: "UTF-8")
      end
      # initialize で登録した拡張は、定義したモジュールの外から利用する。
      FileUtils.cp(File.join(__dir__, "RubyEntries.lean"), dir)
      output, status = Open3.capture2e("lean", "-o", "RubyEntries.olean", "RubyEntries.lean", chdir: dir)
      raise Error, output unless status.success?
      File.write(script, (["import RubyEntries"] + parts).join("\n"), encoding: "UTF-8")
      search = paths.map { |path| File.expand_path(path) }
      # ローダー用の検索先は補助プログラム自身の import には使わない。
      env = { "RUBY_LEAN_PATH" => search.uniq.join(File::PATH_SEPARATOR),
              "LEAN_PATH" => [dir, ENV["LEAN_PATH"]].compact.join(File::PATH_SEPARATOR) }
      output, status = Open3.capture2e(env, "lean", "--run", script, *args)
      raise Error, output unless status.success?
      output
    end

    # 宣言の順序はハッシュの挿入順に依存させない。構成子や再帰子への参照は、
    # それらを生成する帰納型のブロックへの依存として数える。
    class Declarations
      include TSort

      def initialize(checker, local_only: false)
        names = checker.constant_names
        # import した定数は依存先に残す。再宣言すると Lean が重複として拒否する。
        @external = local_only ? names.select { |n| checker.imported_declaration?(n) }.to_set : Set.new
        @info = (names - @external.to_a).to_h { |n| [n, checker.constant_info(n, include_opaque: true)] }
        @rows = {}
        @edges = {}
        @info.each_value do |info|
          next unless owner(info) == info.name
          @dependencies = []
          @rows[info.name] = declaration(info)
          local = @dependencies.reject { |n| @external.include?(n) }
          @edges[info.name] = local.map { |n| owner(@info.fetch(n)) }.uniq - [info.name]
        end
      end

      def each
        tsort_each { |name| yield @rows.fetch(name) }
      end

      # 指定は宣言ブロック単位。帰納型を選ぶと構成子と再帰子も再生成される。
      def write_rows(path, exports = nil)
        if exports
          unknown = exports.keys - @rows.keys
          raise ArgumentError, "unknown declaration blocks: #{unknown}" unless unknown.empty?
        end
        File.open(path, "wb") do |out|
          tsort_each do |name|
            row = @rows.fetch(name)
            mode = exports ? exports.fetch(name, :hidden) : :full
            case mode
            when :hidden then next
            when :full then nil
            when :axiom
              unless %i[definition theorem opaque].include?(row[:kind]) && row[:safety] == :safe
                raise ArgumentError, "cannot expose only the signature of #{name}"
              end
              row = row.slice(:name, :levels, :type, :safety).merge(kind: :axiom)
            else raise ArgumentError, "invalid visibility for #{name}"
            end
            out.puts JSON.generate(row, max_nesting: false)
          end
        end
      end

      def tsort_each_node(&block) = @rows.each_key(&block)
      def tsort_each_child(name, &block) = @edges.fetch(name).each(&block)

      private

      def owner(info)
        case info.kind
        when :constructor then owner(@info.fetch(info.details.fetch(:inductive)))
        when :inductive, :recursor then info.details.fetch(:all).first
        when :quotient then "Quot"
        when :definition
          info.safety == :safe ? info.name : info.details.fetch(:all).first
        else info.name
        end
      end

      def declaration(info)
        case info.kind
        when :quotient
          @dependencies << "Eq"
          { kind: :quotient }
        when :inductive
          members = info.details.fetch(:all).map do |name|
            family = @info.fetch(name)
            ctors = family.details.fetch(:constructors).map { |ctor| entry(@info.fetch(ctor)) }
            entry(family).merge(ctors: ctors)
          end
          members.first.merge(params: info.details.fetch(:params), members: members)
        when :definition
          group = info.details.fetch(:all)
          return entry(info) if info.safety == :safe || (info.safety == :unsafe && group.one?)
          { kind: :mutual, members: group.map { |name| entry(@info.fetch(name)) } }
        else entry(info)
        end
      end

      def entry(info)
        row = { name: parts(info.name), kind: info.kind, safety: info.safety,
                levels: info.levels.map { |n| parts(n) }, type: expression(info.type) }
        if info.value
          row[:value] = expression(info.value)
          row[:group] = info.details.fetch(:all).map { |n| parts(n) }
          row[:hint] = info.details.fetch(:hint) if info.kind == :definition
        end
        row
      end

      def parts(name) = Names.components(name.to_s)

      # Lean の structured name は表示文字列を経由せず、成分の種類と値を保つ。
      # nil は省略された binder name、つまり Name.anonymous を表す。
      def expression_name_parts(name)
        return [] if name.nil?
        return name.components.map(&:last) if name.is_a?(Names::StructuredName)
        canonical = Terms.canonical_binder_name(name)
        return canonical.components.map(&:last) if canonical.is_a?(Names::StructuredName)

        # 非canonicalな既存文字列は一成分の名前として保つ。Names.components
        # で空の区切りや先頭ゼロを捨てて別名へ畳み込まない。
        name.is_a?(String) ? [name] : parts(name)
      end

      def level(u)
        case u
        when Integer then u
        when Array then [u.first, *u.drop(1).map { |part| level(part) }]
        else ["param", parts(Levels.parameter_name(u))]
        end
      end

      # 子を先に置き、共有された部分式には同じ番号を返す。
      def expression(root)
        ids = {}.compare_by_identity
        rows = []
        stack = [[root, false]]
        until stack.empty?
          node, ready = stack.pop
          next if ids.key?(node)
          children = Terms::VARIABLE_CHILDREN.fetch(node.first, [])
          if ready || children.empty?
            row = node.dup
            children.each { |index, _| row[index] = ids.fetch(node[index]) }
            ids[node] = rows.size
            rows << encode(row)
          else
            stack << [node, true]
            children.reverse_each { |index, _| stack << [node[index], false] }
          end
        end
        rows
      end

      def encode(row)
        case row.first
        when "sort" then row[1] = level(row[1])
        when "const", "proj"
          @dependencies << row[1]
          row[1] = parts(row[1])
          row[2] = row[2].map { |u| level(u) } if row.first == "const"
        when "pi", "lam"
          row[3] = expression_name_parts(row[3])
          row[4] ||= "default"
        when "let"
          row[4] = expression_name_parts(row[4])
          row[5] ||= false
        end
        row
      end
    end
  end
end
