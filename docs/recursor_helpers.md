# 再帰子の major premise helper

Lean 4.37.1 の `inductive_reduce_rec` は、major premise を先に通常の constructor 形へ正規化してから計算規則を探します。K-target なら証明の型から nullary constructor を復元できるかを試します。型が proposition なら major を WHNF にせず、データなら WHNF にします。Nat / String literal の変換と、非再帰・単一 constructor・添字なし構造体の eta 展開は別の分岐です。constructor 規則が見つからない、major がまだ足りない、または recursor の universe 引数が合わない場合は stuck のまま返します。

```mermaid
flowchart TD
    A[recursor application] --> B{major argument exists?}
    B -->|no| S[stuck]
    B -->|yes| C{K target?}
    C -->|yes| D[proof typeからnullary constructorを試す]
    C -->|no| E[major typeがPropか確認]
    D --> E
    E -->|Prop| F[証明を展開せずconstructor形を調べる]
    E -->|data| G[majorをWHNF]
    G --> H{literal?}
    H -->|Nat / String| I[対応するconstructorへ変換]
    H -->|other| J{eligible structure?}
    J -->|yes| K[eta constructorとprojection fieldを作る]
    J -->|no| L[majorをそのまま使う]
    F --> M[constructor rule lookup]
    I --> M
    K --> M
    L --> M
    M -->|missing rule or fields| S
    M -->|rule found| N[minor premiseとfieldを適用]
```

直接比較では、`tools/DefEq.lean` と `tools/def_eq_probe.rb` が K-target の普通の添字、metavariable を含む添字、parameter-only metavariable、constructor / eta major、universe 引数不足を照合します。`tools/InductiveWhnf.lean` と `tools/inductive_whnf_parity_probe.rb` は constructor、definition alias、追加引数、K proof、structure eta、constructor projection を major にした計算、opaque structure の stuck projection を Lean と Ruby の `Kernel.whnf` で比べます。`test/inductive_stuck_test.rb` は helper callback の順序、K-target 時の callback 抑制、major 欠落、追加引数を固定します。`test/inductive_whnf_parity_test.rb` は新しい projection major を含む Lean 直接比較を回帰テストにします。

```powershell
ruby tools/def_eq_probe.rb
ruby tools/inductive_whnf_parity_probe.rb
ruby test/conversion_test.rb
ruby test/inductive_stuck_test.rb
```

これらの確認では具体的な意味差は見つかりませんでした。`inductive_is_stuck` は `inductive_reduce_rec` とは異なり、K recursor では major を WHNF にした後に callback を呼ばず、また recursor の universe 引数を検査しません。Ruby 側もこの公開 helper の経路を別に保っています。
