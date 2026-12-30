# ConstantInfo の型別アクセサー

`ConstantInfo` は定数の種別、型、宇宙パラメーター、安全性、補助情報を持つ。Ruby では種別を `kind` で調べ、専用の述語から同じ分類を照会できる。再帰子の major argument は保存済みの位置情報と型から計算する。

```mermaid
flowchart TD
  A[ConstantInfo] --> B{kind}
  B -->|definition| C[has_value は true]
  B -->|theorem| D[C++ has_value は true]
  B -->|opaque| E[allow_opaque のとき has_value]
  B -->|inductive / ctor / recursor / quotient| F[型別の述語]
  G[recursor の counts] --> H[params + motives + minors + indices]
  H --> I[major argument の位置]
  I --> J[type の Pi body を順に進む]
  J --> K[次の Pi domain の定数 head]
```

## C++ と Lean の値判定

Lean 4.37.1 の C++ `constant_info::has_value(allow_opaque)` は definition と theorem を常に値ありとし、opaque は `allow_opaque` が true の場合だけ値ありとする。Ruby の `has_value?` はこの `declaration.h` の規則を再現する。

Lean の高水準 `ConstantInfo.hasValue` は別の規則で、definition は常に true、theorem と opaque は `allowOpaque` が true のときだけ true になる。Ruby の `has_reducible_value?` がこの API に対応する。宣言本体を隠した `ConstantInfo#value` が `nil` でも、種別に基づく値判定は変わらない。

```ruby
info = env.constant_info("proof", include_opaque: false)
info.value                         # nil: 通常の照会では証明本体を隠す
info.has_value?                   # true: C++ declaration.h の判定
info.has_reducible_value?         # false: Lean.ConstantInfo.hasValue
info.has_reducible_value?(allow_opaque: true) # true
```

`is_unsafe?` は安全性が `:unsafe` の場合だけ true になる。`:partial` は別の区分であり、unsafe とは判定しない。

## 再帰子の major argument

`RecursorVal.getMajorIdx` は `params + motives + minors + indices` を返す。`getMajorInduct` は再帰子の型をその数だけ Pi body 側へ進み、次の binder domain の定数 head を返す。Ruby の `major_index` と `major_inductive` は、同じ metadata と型から値を導く。

## 検証

`tools/ConstantInfo.lean` は公式 Lean 4.37.1 で定数種別、安全性、値判定、宇宙パラメーター数、再帰子の major 情報を出力する。`tools/info_probe.rb` は同じ宣言を Ruby 側にも作り、Lean の高水準 `hasValue` と C++ `has_value` の各規則を別々に照合する。

```sh
ruby tools/info_probe.rb
ruby -Itest test/constant_info_accessors_test.rb
```
