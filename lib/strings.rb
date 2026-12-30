# frozen_string_literal: true

require_relative "list_operations"

module MiniLean
  module Strings
    private

    def install_byte_arrays
      byte = const("UInt8")

      element = sort(Levels.succ(:u))
      array = const("Array", :u)
      list = const("List", :u)
      ctor = forall(element) { |a| pi(app(list, a), app(array, a)) }
      inductive({ "Array" => [pi(element, element), { "Array.mk" => ctor }] },
                parameters: 1, levels: [:u])
      to_list = forall(element) { |a| pi(app(array, a), app(list, a)) }
      body = lambda_of(element) { |a| lambda_of(app(array, a)) { |x| proj("Array", 0, x) } }
      polymorphic("Array.toList", [:u], to_list, body)

      data = app(const("Array", 0), byte)
      bytes = const("ByteArray")
      inductive({ "ByteArray" => [sort(1), { "ByteArray.mk" => pi(data, bytes) }] })
      declare("ByteArray.data", pi(bytes, data), lam(bytes, proj("ByteArray", 0, var(0))))
    end

    def install_string_record
      install_byte_arrays
      bytes = const("ByteArray")
      chars = app(const("List", 0), const("Char"))
      install_list_operations
      byte = const("UInt8")
      char = const("Char")
      single = declare("String.utf8EncodeChar", pi(char, app(const("List", 0), byte)), encode_char)
      stream = app(const("List.flatMap", 0, 0), char, byte, single, var(0))
      array = app(const("Array.mk", 0), byte, stream)
      body = lam(chars, app(const("ByteArray.mk"), array))
      encode = declare("List.utf8Encode", pi(chars, bytes), body)
      valid = const("ByteArray.IsValidUTF8")
      intro = forall(bytes) do |b|
        forall(chars) do |xs|
          same = app(const("Eq", 1), bytes, b, app(encode, xs))
          pi(same, app(valid, b))
        end
      end
      constructors = { "ByteArray.IsValidUTF8.intro" => intro }
      inductive({ valid[1] => [pi(bytes, sort(0)), constructors] }, parameters: 1)

      str = const("String")
      ctor = forall(bytes) { |b| pi(app(valid, b), str) }
      inductive({ "String" => [sort(1), { "String.ofByteArray" => ctor }] })
      projection = lam(str, proj("String", 0, var(0)))
      declare("String.toByteArray", pi(str, bytes), projection)
      declare("String.toUTF8", pi(str, bytes), projection)
      proof = forall(str) { |s| app(valid, proj("String", 0, s)) }
      declare("String.isValidUTF8", proof, lam(str, proj("String", 1, var(0))))
      declare("String.ofList", pi(chars, str, name: "data"), lam(chars, string_record(var(0))), hint: 14)
    end

    # 1 文字を 1〜4 バイトに分ける。計算はすべて項として構築し、
    # Char.val の値が分かるまで分岐を保留できるようにする。
    def encode_char
      lambda_of(const("Char")) do |c|
        n = app(const("UInt32.toNat"), app(const("Char.val"), c))
        bytes = app(const("List", 0), const("UInt8"))
        result = byte_sequence(n, 4, 0xf0)
        [[0xffff, 3, 0xe0], [0x7ff, 2, 0xc0], [0x7f, 1, 0]].each do |limit, size, prefix|
          bound = nat_numeral(limit)
          condition = app(const("LE.le", 0), const("Nat"), const("instLENat"), n, bound)
          decision = app(const("Nat.decLe"), n, bound)
          result = app(const("ite", 1), bytes, condition, decision, byte_sequence(n, size, prefix), result)
        end
        result
      end
    end

    # 数値記法の展開後も、リテラルとそれを解釈する辞書の両方が項に残る。
    def nat_numeral(value)
      literal = nat(value)
      app(const("OfNat.ofNat", 0), const("Nat"), literal, app(const("instOfNatNat"), literal))
    end

    def byte_operation(operation, left, right)
      n = const("Nat")
      result = n
      case operation
      when :div then field, lift, instance = "HDiv.hDiv", "instHDiv", "Nat.instDiv"
      when :mod then field, lift, instance = "HMod.hMod", "instHMod", "Nat.instMod"
      when :add
        field, lift, instance = "HAdd.hAdd", "instHAdd", "instAddNat"
        # 公式の符号化式では加算の結果型に borrowed 注釈が残る。
        key = { "str" => { "pre" => "anonymous", "str" => "borrowed" } }
        result = ["mdata", [[key, { "ofBool" => { "v" => true } }]], n]
      end
      dictionary = app(const(lift, 0), n, const(instance))
      app(const(field, 0, 0, 0), n, n, result, dictionary, left, nat_numeral(right))
    end

    def byte_sequence(n, size, prefix)
      byte = const("UInt8")
      tail = app(const("List.nil", 0), byte)
      size.times do |i|
        bits = i.zero? ? n : byte_operation(:div, n, 64**i)
        # 継続バイトは下位 6 ビットを使い、先頭に 10 を置く。
        first = i == size - 1
        if size == 1
          code = n
        else
          # 先頭バイトの空きは 2, 3, 4 バイト列の順に 5, 4, 3 ビット。
          modulus = first ? 2**(7 - size) : 64
          payload = byte_operation(:mod, bits, modulus)
          code = byte_operation(:add, payload, first ? prefix : 0x80)
        end
        tail = app(const("List.cons", 0), byte, app(const("UInt8.ofNat"), code), tail)
      end
      tail
    end

    def literal_list(type, values, constructor)
      tail = app(const("List.nil", 0), type)
      values.reverse_each do |n|
        item = app(const(constructor), nat(n))
        tail = app(const("List.cons", 0), type, item, tail)
      end
      tail
    end

    def string_of_list?(term)
      term in ["app", ["const", "String.ofList", []], _]
    end

    # 公式と同じく、リテラルの射影も環境内の String.ofList を経由する。
    def expand_string(text)
      chars = literal_list(const("Char"), text.codepoints, "Char.ofNat")
      whnf(app(const("String.ofList"), chars))
    end

    # 正当性の証拠を再符号化した結果との等式から作る。
    def string_record(chars)
      bytes = app(const("List.utf8Encode"), chars)
      refl = app(const("rfl", 1), const("ByteArray"), bytes)
      proof = app(const("ByteArray.IsValidUTF8.intro"), bytes, chars, refl)
      app(const("String.ofByteArray"), bytes, proof)
    end
  end
end
