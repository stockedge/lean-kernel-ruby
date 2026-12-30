# 組み込み名を持つ帰納型の宣言検査

Lean 4.37.1 の kernel は、`Nat`、`Bool`、`String` という名前だけを理由に帰納型の形を固定しない。帰納型として登録できるかは一般の帰納型検査で決まり、組み込み名に固有の形状チェックは追加されない。例えば、空の `Nat : Prop`、二つの構成子を持つ `Nat : Type`、一つだけ構成子を持つ `Bool : Type`、空の `String : Prop` は、空の環境で `Environment.addDeclCore` に渡すとすべて受理される。

組み込み名が特別に扱われるのは、登録後の型検査や簡約がその名前を参照する箇所である。名前だけで標準の帰納法や演算の形を補うことはない。宣言時に働くのは通常の名前衝突検査であり、たとえば `Nat.rec` を先に宣言すると `Nat` の生成する再帰子と衝突して拒否される。`Nat.zero` を先に宣言した場合も、`Nat` にその構成子を含めると拒否される。構成子を含まない `Nat` は `Nat.zero` と衝突しない。

```text
Declaration.Induct
      │
      ▼
一般の帰納型検査 ── 型・構成子・再帰子名の確認
      │
      ├── 成功: 組み込み名でも登録
      └── 衝突: 既存名があれば拒否
```

商型の `Eq` 前提条件は別に明示検査される。Ruby 側の `check_equality_family` と `tools/Quotient.lean` / `tools/quotient_probe.rb` の差分検査で扱う。今回追加した `tools/PrimitiveValidation.lean` と `tools/primitive_validation_probe.rb` は、上の組み込み名と衝突ケースを公式 kernel と Ruby の両方で実行する。公式 Lean との比較は `ruby tools/primitive_validation_probe.rb`、Lean を必要としない Ruby 単体テストは `ruby -Itest test/primitive_validation_test.rb` で実行できる。
