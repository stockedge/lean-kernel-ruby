# frozen_string_literal: true

module MiniLean
  module Strings
    private

    def install_byte_arrays
      byte = declare("UInt8", sort(1))
      declare("UInt8.ofNat", pi(const("Nat"), byte))
      declare("UInt8.toNat", pi(byte, const("Nat")))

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
      encode = declare("List.utf8Encode", pi(chars, bytes))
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
      declare("String.ofList", pi(chars, str))
    end

    def literal_list(type, values, constructor)
      tail = app(const("List.nil", 0), type)
      values.reverse_each do |n|
        item = app(const(constructor), nat(n))
        tail = app(const("List.cons", 0), type, item, tail)
      end
      tail
    end

    def byte_array(text)
      bytes = literal_list(const("UInt8"), text.bytes, "UInt8.ofNat")
      app(const("ByteArray.mk"), app(const("Array.mk", 0), const("UInt8"), bytes))
    end

    # 正当性の証拠は元の文字列と、再符号化した結果との等式から作る。
    def expand_string(text)
      chars = literal_list(const("Char"), text.codepoints, "Char.ofNat")
      bytes = app(const("List.utf8Encode"), chars)
      refl = app(const("Eq.refl", 1), const("ByteArray"), bytes)
      proof = app(const("ByteArray.IsValidUTF8.intro"), bytes, chars, refl)
      app(const("String.ofByteArray"), bytes, proof)
    end
  end
end
