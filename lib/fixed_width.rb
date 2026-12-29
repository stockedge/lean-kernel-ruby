# frozen_string_literal: true

module MiniLean
  module FixedWidth
    private

    def install_fixed_width
      install_fin
      install_bitvec
      [8, 16, 32, 64].each { |width| install_uint(width) }
      install_char
    end

    def install_fin
      n = const("Nat")
      le = const("Nat.le")
      refl = forall(n) { |x| app(le, x, x) }
      step = forall(n) do |x|
        forall(n) { |y| pi(app(le, x, y), app(le, x, app(const("Nat.succ"), y))) }
      end
      rules = { "Nat.le.refl" => refl, "Nat.le.step" => step }
      inductive({ "Nat.le" => [pi(n, pi(n, sort(0))), rules] }, parameters: 1)
      lt = declare("Nat.lt", pi(n, pi(n, sort(0))),
                   lambda_of(n) { |x| app(le, app(const("Nat.succ"), x)) })

      fin = const("Fin")
      ctor = forall(n) do |bound|
        forall(n) { |x| pi(app(lt, x, bound), app(fin, bound)) }
      end
      inductive({ "Fin" => [pi(n, sort(1)), { "Fin.mk" => ctor }] }, parameters: 1)
      value = lambda_of(n) { |b| lam(app(fin, b), proj("Fin", 0, var(0))) }
      declare("Fin.val", forall(n) { |b| pi(app(fin, b), n) }, value)
      proof = forall(n) do |b|
        forall(app(fin, b)) { |f| app(lt, proj("Fin", 0, f), b) }
      end
      declare("Fin.isLt", proof, lambda_of(n) { |b| lam(app(fin, b), proj("Fin", 1, var(0))) })
    end

    def capacity(width) = app(const("Nat.pow"), nat(2), width)

    def install_bitvec
      n = const("Nat")
      bv = const("BitVec")
      fin = const("Fin")
      ctor = forall(n) { |w| pi(app(fin, capacity(w)), app(bv, w)) }
      inductive({ "BitVec" => [pi(n, sort(1)), { "BitVec.ofFin" => ctor }] }, parameters: 1)
      to_fin = forall(n) { |w| pi(app(bv, w), app(fin, capacity(w))) }
      declare("BitVec.toFin", to_fin, lambda_of(n) { |w| lam(app(bv, w), proj("BitVec", 0, var(0))) })
      declare("BitVec.toNat", forall(n) { |w| pi(app(bv, w), n) },
              lambda_of(n) { |w| lam(app(bv, w), proj("Fin", 0, proj("BitVec", 0, var(0)))) })

      # この補題は標準ライブラリの証明を省いて型だけを信頼する。
      bound = forall(n) do |w|
        forall(n) { |x| app(const("Nat.lt"), app(const("Nat.mod"), x, capacity(w)), capacity(w)) }
      end
      lemma = declare("MiniLean.modPowBound", bound)
      body = lambda_of(n) do |w|
        lambda_of(n) do |x|
          remainder = app(const("Nat.mod"), x, capacity(w))
          f = app(const("Fin.mk"), capacity(w), remainder, app(lemma, w, x))
          app(const("BitVec.ofFin"), w, f)
        end
      end
      declare("BitVec.ofNat", forall(n) { |w| pi(n, app(bv, w)) }, body)
    end

    def install_uint(width)
      name = "UInt#{width}"
      uint = const(name)
      w = nat(width)
      bits = app(const("BitVec"), w)
      inductive({ name => [sort(1), { "#{name}.ofBitVec" => pi(bits, uint) }] })
      declare("#{name}.toBitVec", pi(uint, bits), lam(uint, proj(name, 0, var(0))))
      n = const("Nat")
      declare("#{name}.ofNat", pi(n, uint),
              lam(n, app(const("#{name}.ofBitVec"), app(const("BitVec.ofNat"), w, var(0)))))
      declare("#{name}.toNat", pi(uint, n),
              lam(uint, app(const("BitVec.toNat"), w, proj(name, 0, var(0)))))
    end

    def install_char
      n = const("Nat")
      u = const("UInt32")
      char = const("Char")
      predicate = lambda_of(n) { |x| true_proposition(scalar_test(x)) }
      declare("Nat.isValidChar", pi(n, sort(0)), predicate)
      body = lam(u, app(const("Nat.isValidChar"), app(const("UInt32.toNat"), var(0))))
      valid = declare("UInt32.isValidChar", pi(u, sort(0)), body)
      ctor = forall(u) { |x| pi(app(valid, x), char) }
      inductive({ "Char" => [sort(1), { "Char.mk" => ctor }] })
      declare("Char.val", pi(char, u), lam(char, proj("Char", 0, var(0))))
      declare("Char.valid", forall(char) { |c| app(valid, proj("Char", 0, c)) },
              lam(char, proj("Char", 1, var(0))))
      declare("Char.toNat", pi(char, n), lam(char, app(const("UInt32.toNat"), proj("Char", 0, var(0)))))
      declare("Char.ofNat", pi(n, char), lambda_of(n) { |x| checked_character(x) })
    end

    def true_proposition(test)
      app(const("Eq", 1), const("Bool"), test, const("Bool.true"))
    end

    # Bool.rec は false の枝が先。D800〜DFFF を飛ばして 10FFFF までを許す。
    def scalar_test(x)
      motive = lam(const("Bool"), const("Bool"))
      upper = app(const("Nat.ble"), x, nat(0x10ffff))
      high = app(const("Bool.rec", 1), motive, const("Bool.false"), upper,
                 app(const("Nat.ble"), nat(0xe000), x))
      app(const("Bool.rec", 1), motive, high, const("Bool.true"),
          app(const("Nat.ble"), x, nat(0xd7ff)))
    end

    def checked_character(x)
      bool = const("Bool")
      char = const("Char")
      refl = const("Eq.refl", 1)
      zero = app(const("UInt32.ofNat"), nat(0))
      fallback = app(const("Char.mk"), zero, app(refl, bool, const("Bool.true")))

      # UInt32 に縮める前に上限を検査する。2^32 + 65 を A にしてはいけない。
      value = app(const("UInt32.ofNat"), x)
      test = scalar_test(app(const("UInt32.toNat"), value))
      # 分岐の結果を b として test = b を受け取る。true の枝ではこれが妥当性の証明。
      motive = lambda_of(bool) { |b| pi(app(const("Eq", 1), bool, test, b), char) }
      invalid = lam(app(const("Eq", 1), bool, test, const("Bool.false")), fallback)
      valid = lambda_of(true_proposition(test)) { |h| app(const("Char.mk"), value, h) }
      checked = app(const("Bool.rec", 1), motive, invalid, valid, test, app(refl, bool, test))
      app(const("Bool.rec", 1), lam(bool, char), fallback, checked,
          app(const("Nat.ble"), x, nat(0x10ffff)))
    end
  end
end
