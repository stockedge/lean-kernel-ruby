# frozen_string_literal: true

module MiniLean
  module Strings
    private

    # List.rec の三つ目の分岐引数は、残りのリストを処理した結果。
    def fold_list(element, input_level, output, output_level, empty, list)
      head, tail, rest = Array.new(3) { local }
      input = app(const("List", input_level), element)
      step = close([[head, element], [tail, input], [rest, output]], yield(head, rest), "lam")
      motive = lam(input, output)
      app(const("List.rec", Levels.succ(output_level), input_level), element, motive, empty, step, list)
    end

    def install_list_operations
      a, b, xs, ys, f = Array.new(5) { local }
      alpha = [a, sort(Levels.succ(:u))]
      beta = [b, sort(Levels.succ(:v))]
      list_a = app(const("List", :u), a)
      list_b = app(const("List", :v), b)
      nil_a = app(const("List.nil", :u), a)
      nil_b = app(const("List.nil", :v), b)

      inputs = [alpha, [xs, list_a], [ys, list_a]]
      body = fold_list(a, :u, list_a, :u, ys, xs) do |x, rest|
        app(const("List.cons", :u), a, x, rest)
      end
      polymorphic("List.append", [:u], close(inputs, list_a), close(inputs, body, "lam"))

      inputs = [alpha, beta, [f, pi(a, b)], [xs, list_a]]
      body = fold_list(a, :u, list_b, :v, nil_b, xs) do |x, rest|
        app(const("List.cons", :v), b, app(f, x), rest)
      end
      polymorphic("List.map", %i[u v], close(inputs, list_b), close(inputs, body, "lam"))

      inputs = [alpha, [xs, app(const("List", :u), list_a)]]
      body = fold_list(list_a, :u, list_a, :u, nil_a, xs) do |chunk, rest|
        app(const("List.append", :u), a, chunk, rest)
      end
      polymorphic("List.flatten", [:u], close(inputs, list_a), close(inputs, body, "lam"))

      inputs = [alpha, beta, [f, pi(a, list_b)], [xs, list_a]]
      chunks = app(const("List.map", :u, :v), a, list_b, f, xs)
      body = app(const("List.flatten", :v), b, chunks)
      polymorphic("List.flatMap", %i[u v], close(inputs, list_b), close(inputs, body, "lam"))
    end
  end
end
