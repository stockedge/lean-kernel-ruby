# frozen_string_literal: true

require "objspace"
require_relative "../lib/term_index"

# Baseline implementation of the previous shape-key representation.
class ArrayShapeTermIndex < MiniLean::TermIndex
  def id(root)
    return @by_object[root] if @by_object.key?(root)

    stack = [root]
    until stack.empty?
      current = stack.last
      if @by_object.key?(current)
        stack.pop
        next
      end
      children = current.is_a?(Struct) ? current.to_a : current
      if children.first == "mdata" && children.size == 3
        children = ["mdata", Metadata.new(metadata_value(children[1])), children[2]]
      end
      children.reverse_each do |child|
        stack << child if composite?(child) && !@by_object.key?(child)
      end
      next unless stack.last.equal?(current)

      children = alpha_parts(children) if @ignore_binder_names
      key = [current.class]
      children.each { |child| key << shape_component(child) }
      @by_object[current] = @by_shape[key] ||= @by_shape.length
      index = @by_object[current]
      unless @ranges[index]
        if @ignore_binder_names
          height = 1
          children.each do |child|
            next unless composite?(child)
            height = [height, 1 + @heights.fetch(@by_object[child])].max
          end
          @heights[index] = height
        end
        if children.first == "mdata" && composite?(children[2])
          body = @by_object[children[2]]
          @ranges[index] = @ranges.fetch(body)
          @has_fvar[index] = @has_fvar.fetch(body)
        else
          @ranges[index] = loose_range(children)
          @has_fvar[index] = children.first == "fvar" || children.any? do |child|
            composite?(child) && @has_fvar.fetch(@by_object[child])
          end
        end
      end
      stack.pop
    end
    @by_object[root]
  end

  private
end

module TermIndexMemoryProbe
  extend MiniLean::Terms
  module_function

  def terms
    nat = const("Nat")
    shared = lam(nat, app(const("sharedFn"), var(0)))
    values = [shared]
    1_200.times do |i|
      unique = app(const("Probe.unique#{i}"), var(i % 5))
      values << app(const("Probe.apply#{i % 19}"), shared, unique)
      values << bind(nat, unique, app(const("Probe.use#{i % 7}"), var(0), var(i % 4)))
    end
    values
  end

  def retained_bytes(index)
    roots = %i[@by_shape @leaf_ids @class_ids @ranges @heights @has_fvar].map do |name|
      index.instance_variable_get(name)
    end
    seen = {}.compare_by_identity
    pending = roots
    bytes = 0
    until pending.empty?
      value = pending.pop
      next unless value.is_a?(Array) || value.is_a?(Hash) || value.is_a?(String) || value.is_a?(Struct)
      next if seen.key?(value)

      seen[value] = true
      bytes += ObjectSpace.memsize_of(value)
      case value
      when Hash
        value.each { |key, item| pending << key << item }
      when Array, Struct
        value.each { |item| pending << item }
      end
    end
    bytes
  end

  def sample(index_class, expressions)
    GC.start
    index = index_class.new
    started = Process.clock_gettime(Process::CLOCK_MONOTONIC)
    ids = expressions.map { |term| index.id(term) }
    elapsed = Process.clock_gettime(Process::CLOCK_MONOTONIC) - started
    [ids, retained_bytes(index), elapsed, index.instance_variable_get(:@by_shape).size]
  end

  def median(values) = values.sort[values.size / 2]

  def run
    expressions = terms
    old_samples = 3.times.map { sample(ArrayShapeTermIndex, expressions) }
    new_samples = 3.times.map { sample(MiniLean::TermIndex, expressions) }
    old_ids, old_shapes = old_samples.first.values_at(0, 3)
    new_ids, new_shapes = new_samples.first.values_at(0, 3)
    raise "shape IDs changed" unless old_ids == new_ids
    raise "shape counts changed" unless old_shapes == new_shapes

    old_bytes = median(old_samples.map { |sample| sample[1] })
    new_bytes = median(new_samples.map { |sample| sample[1] })
    old_seconds = median(old_samples.map { |sample| sample[2] })
    new_seconds = median(new_samples.map { |sample| sample[2] })

    puts "terms=#{expressions.size} shapes=#{new_shapes}"
    puts "array_keys retained_bytes=#{old_bytes} seconds=#{format('%.3f', old_seconds)}"
    puts "packed_keys retained_bytes=#{new_bytes} seconds=#{format('%.3f', new_seconds)}"
    puts "retained_delta_percent=#{format('%.1f', (new_bytes - old_bytes) * 100.0 / old_bytes)}"
    puts "runtime_delta_percent=#{format('%.1f', (new_seconds - old_seconds) * 100.0 / old_seconds)}"
  end
end

TermIndexMemoryProbe.run if $PROGRAM_NAME == __FILE__
