# frozen_string_literal: true

require "fileutils"
require_relative "limit_probe"

source_root = ARGV.shift || ENV["LEAN_4371_SOURCE"]
abort "使い方: ruby tools/heartbeat_cache_probe.rb <Lean 4.37.1ソースdir>" unless source_root
source_path = File.join(source_root, "tests", "elab", "kernelMaxRecDepth.lean")
abort "公式Lean 4.37.1ソースが見つかりません: #{source_path}" unless File.file?(source_path)

FileUtils.mkdir_p("tmp")
LimitProbe.compare(File.read(source_path, encoding: "UTF-8"))
