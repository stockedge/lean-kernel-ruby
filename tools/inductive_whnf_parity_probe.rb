# frozen_string_literal: true

require "open3"
require "rbconfig"

def capture!(*command)
  stdout, stderr, status = Open3.capture3(*command)
  raise "#{command.join(' ')} failed (#{status.exitstatus}):\n#{stderr}#{stdout}" unless status.success?

  stdout
end

native = capture!("lean", "tools/InductiveWhnf.lean")
ruby = capture!(RbConfig.ruby, "tools/inductive_stuck_probe.rb")

parse_whnf = lambda do |output, source|
  output.lines.filter_map do |line|
    match = line.match(/^IWHNF ([\w.-]+) (true|false)$/)
    [match[1], match[2]] if match
  end.to_h.tap do |rows|
    raise "#{source} emitted no IWHNF rows" if rows.empty?
  end
end

native_rows = parse_whnf.call(native, "Lean")
ruby_rows = parse_whnf.call(ruby, "Ruby")
unless native_rows.keys.sort == ruby_rows.keys.sort
  raise "IWHNF labels differ: Lean=#{native_rows.keys.sort.inspect}, Ruby=#{ruby_rows.keys.sort.inspect}"
end

native_rows.keys.sort.each do |label|
  unless native_rows.fetch(label) == ruby_rows.fetch(label)
    raise "IWHNF #{label} differs: Lean=#{native_rows.fetch(label)}, Ruby=#{ruby_rows.fetch(label)}"
  end
  raise "IWHNF #{label} failed its expected result" unless native_rows.fetch(label) == "true"

  puts "IWHNF #{label} #{native_rows.fetch(label)}"
end

unless native.match?(/^IMAJOR alias-literal true$/) && ruby.match?(/^IMAJOR I shape 1$/)
  raise "majorAlias WHNF is not the raw Nat literal 1"
end
puts "IMAJOR alias-shape raw-nat-1 true"
