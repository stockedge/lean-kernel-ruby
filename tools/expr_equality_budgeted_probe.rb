# frozen_string_literal: true

require "open3"
require_relative "../lib/prelude"

module ExprEqualityBudgetedProbe
  module_function

  def cases
    lam = ->(name) { ["lam", ["sort", 0], ["var", 0], name, "default"] }
    shared_fn = ["const", "f", []]
    shared_left = lam.call("x")
    shared_right = lam.call("p")
    shared_l = ["app", ["app", shared_fn, shared_left], shared_left]
    shared_r = ["app", ["app", shared_fn, shared_right], shared_right]
    unshared_l = ["app", ["app", shared_fn, lam.call("x")], lam.call("y")]
    unshared_r = ["app", ["app", shared_fn, lam.call("p")], lam.call("q")]
    deep_apps = lambda do |depth, base_name|
      term = ["const", base_name, []]
      depth.times { term = ["app", term, ["sort", 0]] }
      term
    end
    shared_dag = lambda do |depth, base_name|
      term = ["const", base_name, []]
      depth.times { term = ["app", term, term] }
      term
    end
    left_string = +"é"
    right_string = +"é"
    data_string = ->(value) { { "ofString" => { "v" => value } } }
    data_nat = { "ofNat" => { "v" => (1 << 80) } }
    data_syntax_atom = lambda do |value|
      { "ofSyntax" => { "v" => { "atom" => { "info" => "none", "val" => value } } } }
    end
    syntax_missing = { "ofSyntax" => { "v" => "missing" } }
    syntax_synthetic = lambda do |value|
      { "ofSyntax" => { "v" => { "atom" => {
        "info" => { "synthetic" => { "canonical" => true, "pos" => { "byteIdx" => 1 }, "endPos" => { "byteIdx" => 4 } } },
        "val" => value
      } } } }
    end
    syntax_node = lambda do |value|
      { "ofSyntax" => { "v" => { "node" => {
        "info" => { "synthetic" => { "canonical" => true, "pos" => { "byteIdx" => 1 }, "endPos" => { "byteIdx" => 4 } } },
        "kind" => { "str" => { "pre" => "anonymous", "str" => "kind" } },
        "args" => [{ "atom" => { "info" => "none", "val" => value } }]
      } } } }
    end
    syntax_node_no_info = lambda do |value|
      { "ofSyntax" => { "v" => { "node" => {
        "info" => "none",
        "kind" => { "str" => { "pre" => "anonymous", "str" => "kind" } },
        "args" => [{ "atom" => { "info" => "none", "val" => value } }]
      } } } }
    end
    syntax_large_pos = lambda do |value|
      { "ofSyntax" => { "v" => { "atom" => {
        "info" => { "synthetic" => { "canonical" => true, "pos" => { "byteIdx" => 1 << 80 },
          "endPos" => { "byteIdx" => 1 << 80 } } },
        "val" => value
      } } } }
    end
    name_json = ->(text) { { "str" => { "pre" => "anonymous", "str" => text } } }
    pre_resolved = [
      { "namespace" => { "ns" => name_json.call("ns") } },
      { "decl" => { "n" => name_json.call("C"), "fields" => ["field"] } }
    ]
    syntax_ident = lambda do |info, value|
      { "ofSyntax" => { "v" => { "ident" => {
        "info" => info,
        "rawVal" => { "str" => value, "startPos" => { "byteIdx" => 0 }, "stopPos" => { "byteIdx" => value.bytesize } },
        "val" => name_json.call("x"),
        "preresolved" => pre_resolved
      } } } }
    end
    syntax_original = lambda do |leading, trailing|
      { "ofSyntax" => { "v" => { "atom" => {
        "info" => { "original" => {
          "leading" => { "str" => leading, "startPos" => { "byteIdx" => 0 }, "stopPos" => { "byteIdx" => leading.bytesize } },
          "pos" => { "byteIdx" => 0 },
          "trailing" => { "str" => trailing, "startPos" => { "byteIdx" => 0 }, "stopPos" => { "byteIdx" => trailing.bytesize } },
          "endPos" => { "byteIdx" => 2 }
        } },
        "val" => left_string
      } } } }
    end
    synthetic_info = { "synthetic" => { "canonical" => true, "pos" => { "byteIdx" => 1 }, "endPos" => { "byteIdx" => 3 } } }
    metadata = lambda do |data|
      ["mdata", [["key", data]], ["sort", 0]]
    end

    [
      ["shared-3", :eqv, shared_l, shared_r, 3],
      ["unshared-3", :eqv, unshared_l, unshared_r, 3],
      ["unshared-4", :eqv, unshared_l, unshared_r, 4],
      ["deep-app-0", :equal, deep_apps.call(512, left_string), deep_apps.call(512, right_string), 0],
      ["deep-app-512", :equal, deep_apps.call(512, left_string), deep_apps.call(512, right_string), 512],
      ["deep-app-513", :equal, deep_apps.call(512, left_string), deep_apps.call(512, right_string), 513],
      ["shared-dag-12-0", :equal, shared_dag.call(12, left_string), shared_dag.call(12, right_string), 0],
      ["shared-dag-12-78", :equal, shared_dag.call(12, left_string), shared_dag.call(12, right_string), 78],
      ["shared-dag-12-79", :equal, shared_dag.call(12, left_string), shared_dag.call(12, right_string), 79],
      ["binder-name-0", :equal, lam.call("x"), lam.call("y"), 0],
      ["binder-name-1", :equal, lam.call("x"), lam.call("y"), 1],
      ["string-literal-1", :equal, ["str", left_string], ["str", right_string], 1],
      ["string-literal-2", :equal, ["str", left_string], ["str", right_string], 2],
      ["string-literal-different-0", :equal, ["str", left_string], ["str", +"ø"], 0],
      ["metadata-string-3", :equal, metadata.call(data_string.call(left_string)),
       metadata.call(data_string.call(right_string)), 3],
      ["metadata-string-4", :equal, metadata.call(data_string.call(left_string)),
       metadata.call(data_string.call(right_string)), 4],
      ["metadata-nat-2", :equal, metadata.call(data_nat), metadata.call(data_nat.dup), 2],
      ["metadata-bool-2", :equal, metadata.call({ "ofBool" => { "v" => true } }),
       metadata.call({ "ofBool" => { "v" => true } }), 2],
      ["metadata-name-2", :equal, metadata.call({ "ofName" => { "v" => name_json.call("tag") } }),
       metadata.call({ "ofName" => { "v" => name_json.call("tag") } }), 2],
      ["metadata-int-2", :equal, metadata.call({ "ofInt" => { "v" => -(1 << 80) } }),
       metadata.call({ "ofInt" => { "v" => -(1 << 80) } }), 2],
      ["metadata-syntax-atom-13", :equal, metadata.call(data_syntax_atom.call(left_string)),
       metadata.call(data_syntax_atom.call(right_string)), 13],
      ["metadata-syntax-atom-14", :equal, metadata.call(data_syntax_atom.call(left_string)),
       metadata.call(data_syntax_atom.call(right_string)), 14],
      ["metadata-syntax-missing-2", :equal, metadata.call(syntax_missing), metadata.call(syntax_missing.dup), 2],
      ["metadata-syntax-synthetic-17", :equal, metadata.call(syntax_synthetic.call(left_string)),
       metadata.call(syntax_synthetic.call(right_string)), 17],
      ["metadata-syntax-synthetic-18", :equal, metadata.call(syntax_synthetic.call(left_string)),
       metadata.call(syntax_synthetic.call(right_string)), 18],
      ["metadata-syntax-info-diff-15", :equal, metadata.call(data_syntax_atom.call(left_string)),
       metadata.call(syntax_synthetic.call(right_string)), 15],
      ["metadata-syntax-info-diff-16", :equal, metadata.call(data_syntax_atom.call(left_string)),
       metadata.call(syntax_synthetic.call(right_string)), 16],
      ["metadata-syntax-node-39", :equal, metadata.call(syntax_node.call(left_string)),
       metadata.call(syntax_node.call(right_string)), 39],
      ["metadata-syntax-node-40", :equal, metadata.call(syntax_node.call(left_string)),
       metadata.call(syntax_node.call(right_string)), 40],
      ["metadata-syntax-node-info-diff-37", :equal, metadata.call(syntax_node_no_info.call(left_string)),
       metadata.call(syntax_node.call(right_string)), 37],
      ["metadata-syntax-node-info-diff-38", :equal, metadata.call(syntax_node_no_info.call(left_string)),
       metadata.call(syntax_node.call(right_string)), 38],
      ["metadata-syntax-large-pos-81", :equal, metadata.call(syntax_large_pos.call(left_string)),
       metadata.call(syntax_large_pos.call(right_string)), 81],
      ["metadata-syntax-large-pos-82", :equal, metadata.call(syntax_large_pos.call(left_string)),
       metadata.call(syntax_large_pos.call(right_string)), 82],
      ["metadata-syntax-large-pos-info-diff-47", :equal, metadata.call(data_syntax_atom.call(left_string)),
       metadata.call(syntax_large_pos.call(right_string)), 47],
      ["metadata-syntax-large-pos-info-diff-48", :equal, metadata.call(data_syntax_atom.call(left_string)),
       metadata.call(syntax_large_pos.call(right_string)), 48],
      ["metadata-syntax-ident-79", :equal, metadata.call(syntax_ident.call("none", left_string)),
       metadata.call(syntax_ident.call(synthetic_info, right_string)), 79],
      ["metadata-syntax-ident-80", :equal, metadata.call(syntax_ident.call("none", left_string)),
       metadata.call(syntax_ident.call(synthetic_info, right_string)), 80],
      ["metadata-syntax-ident-82", :equal, metadata.call(syntax_ident.call("none", left_string)),
       metadata.call(syntax_ident.call(synthetic_info, right_string)), 82],
      ["metadata-syntax-ident-84", :equal, metadata.call(syntax_ident.call("none", left_string)),
       metadata.call(syntax_ident.call(synthetic_info, right_string)), 84],
      ["metadata-syntax-original-45", :equal, metadata.call(syntax_original.call(left_string, right_string)),
       metadata.call(syntax_original.call(right_string, left_string)), 45],
      ["metadata-syntax-original-46", :equal, metadata.call(syntax_original.call(left_string, right_string)),
       metadata.call(syntax_original.call(right_string, left_string)), 46],
      ["nested-hash-mismatch-0", :eqv,
       ["app", ["const", "f", []], ["const", "A", []]],
       ["app", ["const", "f", []], ["const", "B", []]], 0],
      ["universe-hash-mismatch-0", :eqv, ["const", "C", [:u]], ["const", "C", [:v]], 0]
    ]
  end

  def ruby_result(relation, left, right, budget)
    value = if relation == :equal
              MiniLean::Terms.expr_equal_budgeted(left, right, budget)
            else
              MiniLean::Terms.expr_eqv_budgeted(left, right, budget)
            end
    { true: "true", false: "false", exhausted: "undef" }.fetch(value)
  end

  def compare
    lean_file = File.join(__dir__, "expr_equality_budgeted_probe.lean")
    output, process = Open3.capture2e("lean", "--run", lean_file, stdin_data: "é\né\n")
    abort output unless process.success?
    official = output.lines.filter_map do |line|
      match = line.match(/^EXPREQ_BUDGET (\S+) (true|false|undef)$/)
      [match[1], match[2]] if match
    end.to_h
    ruby = cases.to_h do |label, relation, left, right, budget|
      [label, ruby_result(relation, left, right, budget)]
    end
    abort "Lean: #{official.inspect}\nRuby: #{ruby.inspect}" unless official == ruby
    official.each { |label, result| puts "EXPREQ_BUDGET #{label} #{result}" }
  end
end

ExprEqualityBudgetedProbe.compare if $PROGRAM_NAME == __FILE__
