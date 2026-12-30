# frozen_string_literal: true

require "open3"
require_relative "../lib/prelude"

module TraversalParityProbe
  extend MiniLean::Terms
  module_function

  def ruby_rows
    f = const("f")
    a = const("A")
    b = const("B")
    c = const("C")
    d = const("D")
    term = app(f, var(2), var(1), var(0))
    substitutions = [a, b, c, d]
    rows = {}
    rows["instantiateRange"] = instantiate_range(term, 1, 3, substitutions) == app(f, var(0), c, b)
    rows["instantiateRevRange"] = instantiate_rev_range(term, 1, 3, substitutions) == app(f, var(0), b, c)
    under_binder = lam(const("Nat"), app(f, var(2), var(1), var(0)))
    rows["instantiateUnderBinder"] = instantiate(under_binder, [a, b]) ==
      lam(const("Nat"), app(f, b, a, var(0)))

    x = ["fvar", :x]
    y = ["fvar", :y]
    m = ["mvar", :m]
    rows["abstractRange"] = abstract_range(app(f, x, y, m), 2, [x, y, m]) == app(f, var(1), var(0), m)
    rows["abstractDuplicate"] = abstract(app(f, x), [x, x]) == app(f, var(0))

    partial = app(f, a)
    root = app(partial, b)
    rows["replacePrunesChildren"] = replace_expr(root) { |node| const("C") if node.equal?(partial) } == app(c, b)
    rows["findSeesPartialApplication"] = find_expr(root) { |node| node.equal?(partial) }.equal?(partial)
    rows["findExtSkipsPartialApplication"] = find_ext_expr(root) do |node|
      node.equal?(partial) ? :found : :visit
    end.nil?
    rows["findExtDonePrunes"] = find_ext_expr(root) { |node| node.equal?(root) ? :done : :found }.nil?

    nested = lam(const("Nat"), app(f, var(0)))
    nested_visits = []
    for_each_expr(nested) { |node, depth| nested_visits << [node, depth]; true }
    rows["forEachNestedCount"] = nested_visits.length == 5
    rows["forEachNestedOffsets"] = nested_visits.sum(&:last) == 3
    shared = app(const("g"), a)
    dag = app(shared, shared)
    dag_visits = []
    for_each_expr(dag, with_offset: false) { |node| dag_visits << node; true }
    rows["forEachSharedCount"] = dag_visits.length == 4
    shared_fvar = ["fvar", :shared]
    fvar_visits = []
    for_each_expr(app(f, shared_fvar, shared_fvar), with_offset: false) { |node| fvar_visits << node; true }
    rows["forEachSharedFVarCount"] = fvar_visits.length == 4
    const_visits = []
    for_each_expr(app(f, a, a), with_offset: false) { |node| const_visits << node; true }
    rows["forEachAtomicConstCount"] = const_visits.length == 5
    repeated = ["lam", shared, shared]
    repeated_visits = []
    for_each_expr(repeated) { |node, depth| repeated_visits << [node, depth]; true }
    rows["forEachScopeSensitiveCount"] = repeated_visits.length == 7
    rows["forEachScopeSensitiveOffsets"] = repeated_visits.sum(&:last) == 3
    rows
  end

  def native_rows
    exe = File.expand_path("../tmp/traversal_native.exe", __dir__)
    raise "run tools/build_traversal_native.ps1 first" unless File.file?(exe)
    stdout, stderr, status = Open3.capture3(exe)
    raise "native traversal probe failed (#{status.exitstatus}): #{stdout}\n#{stderr}" unless status.success?

    stdout.lines.filter_map do |line|
      match = line.match(/^TRAV (\S+) (true|false)$/)
      [match[1], match[2] == "true"] if match
    end.to_h
  end

  def ruby_order_rows
    partial_root = app(app(const("f"), const("A")), const("B"))
    open_at_depths = lam(const("Nat"), app(lam(const("Nat"), var(1)), var(0)))
    metadata_projection = ["mdata", [], lam(const("Nat"), ["proj", "P", 0, var(0)])]
    {
      "partialApplications" => encode_order(partial_root),
      "openAtDepths" => encode_order(open_at_depths),
      "metadataProjectionOffsets" => encode_order(metadata_projection),
      "earlyStop" => encode_order(partial_root, stop_after_first: true)
    }
  end

  def native_order_rows
    exe = File.expand_path("../tmp/traversal_native.exe", __dir__)
    stdout, stderr, status = Open3.capture3(exe)
    raise "native traversal probe failed (#{status.exitstatus}): #{stdout}\n#{stderr}" unless status.success?

    stdout.lines.filter_map do |line|
      match = line.match(/^TRAVSEQ (\S+) (\d+)$/)
      [match[1], Integer(match[2])] if match
    end.to_h
  end

  def encode_order(term, stop_after_first: false)
    kind_codes = { "var" => 0, "fvar" => 1, "mvar" => 2, "sort" => 3,
                   "const" => 4, "app" => 5, "lam" => 6, "pi" => 7,
                   "let" => 8, "lit" => 9, "mdata" => 10, "proj" => 11 }
    encoded = 0
    index = 0
    for_each_expr(term) do |node, depth|
      encoded |= (kind_codes.fetch(node.first) + 16 * depth) << (index * 8)
      index += 1
      !stop_after_first || index == 1 ? !stop_after_first : true
    end
    encoded
  end

  def compare
    official = native_rows
    ruby = ruby_rows
    raise "Lean/Ruby traversal labels differ: #{official.keys} vs #{ruby.keys}" unless official.keys.sort == ruby.keys.sort
    official.each do |label, expected|
      actual = ruby.fetch(label)
      raise "traversal mismatch at #{label}: Lean=#{expected}, Ruby=#{actual}" unless expected == actual
    end
    official_order = native_order_rows
    ruby_order = ruby_order_rows
    raise "Lean/Ruby traversal order labels differ: #{official_order.keys} vs #{ruby_order.keys}" unless official_order.keys.sort == ruby_order.keys.sort
    official_order.each do |label, expected|
      actual = ruby_order.fetch(label)
      raise "traversal order mismatch at #{label}: Lean=#{expected}, Ruby=#{actual}" unless expected == actual
    end
    puts "TRAVERSAL native/Ruby parity: #{official.size} direct API cases and #{official_order.size} exact visit orders matched"
  end
end

TraversalParityProbe.compare if $PROGRAM_NAME == __FILE__
