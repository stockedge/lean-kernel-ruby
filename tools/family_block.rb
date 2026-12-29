# frozen_string_literal: true

require_relative "../lib/inductive"

# 一つのブロックは一度に宣言する型と、そこから生成される再帰子を表す。
class FamilyBlock
  def initialize(families, parameters: 0, auxiliary: 0)
    @families = families
    @parameters = parameters
    @recursors = families.keys.map { |name| MiniLean::Inductive.append_name(name, "rec") }
    auxiliary.times { |i| @recursors << MiniLean::Inductive.append_name(families.keys.first, "rec_#{i + 1}") }
  end

  def names
    @families.flat_map do |name, cases|
      [name, *cases.map { |suffix| MiniLean::Inductive.append_name(name, suffix) }]
    end + @recursors
  end

  def compare(checker, types)
    group = @families.to_h do |name, cases|
      ctors = cases.to_h do |suffix|
        ctor = MiniLean::Inductive.append_name(name, suffix)
        [ctor, types.fetch(ctor).type]
      end
      [name, [types.fetch(name).type, ctors]]
    end
    levels = types.fetch(@families.keys.first).params
    checker.inductive(group, parameters: @parameters, levels: levels)
    @recursors.each do |name|
      types.fetch(name).compare(checker)
      puts "matched #{name}"
    end
  end
end
