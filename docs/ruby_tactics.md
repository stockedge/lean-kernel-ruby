# Ruby から tactic で証明項を組み立てる

この DSL は Ruby の tactic が証明を作り、`MiniLean::Checker` が完成した項を検査する小さな実験です。tactic の成功を信頼の根拠にはしません。`intro`、`assumption`、利用者が登録した tactic、どれも最後に同じ checker を通ります。

```mermaid
flowchart TD
  A["目標の型"] --> B["intro が Π の束縛を開く"]
  B --> C["assumption または user tactic が項を返す"]
  C --> D["導入した束縛を λ で閉じる"]
  D --> E{"Checker#check が受理？"}
  E -->|はい| F["検査済みの項を返す"]
  E -->|いいえ| G["MiniLean::Error"]
```

## 恒等関数を証明する

```ruby
require_relative "../lib/tactics"

checker = MiniLean::Checker.new
goal = checker.pi(
  checker.sort(1),
  checker.pi(checker.var(0), checker.var(1), name: "x"),
  name: "A"
)

proof = MiniLean::Tactics::Proof.new(checker, goal).run do
  intro("A")
  intro("x")
  assumption
end
```

目標は `∀ (A : Type), ∀ (x : A), A` です。最初の `intro` で型 `A` を、次で値 `x` を仮定に加えます。最後の目標型 `A` と仮定 `x : A` が合うので、`assumption` は `x` を返します。DSL がそれを二つの lambda で閉じ、完成した式を checker に渡します。

```mermaid
flowchart LR
  A["∀ A : Type"] --> B["intro A"]
  B --> C["∀ x : A"]
  C --> D["intro x"]
  D --> E["目標 A / 仮定 x : A"]
  E --> F["assumption は x を返す"]
  F --> G["fun A => fun x => x"]
```

`assumption` は開いた仮定の型と目標型の構造を比較します。定義を展開する必要がある場合など、より強い選択をしたい場合は利用者 tactic から項を返し、最終判断を checker に任せます。

## 利用者 tactic を追加する

```ruby
registry = MiniLean::Tactics::Registry.default
registry.register(:named_hypothesis) do |proof_state, name|
  proof_state.solve!(proof_state.goal.hypothesis(name))
end

proof = MiniLean::Tactics::Proof.new(checker, goal, tactics: registry).run do
  intro("A")
  intro("x")
  apply(:named_hypothesis, "x")
end
```

標準の `user` tactic は callback に読み取り用の `Goal` を渡し、返された式を候補にします。

```ruby
proof = MiniLean::Tactics::Proof.new(checker, goal).run do
  intro("A")
  intro("x")
  user { |open_goal| open_goal.hypothesis("x") }
end
```

利用者 tactic は任意の Ruby コードです。返した式は信用されず、lambda で閉じた後に `checker.check(candidate, goal)` で再検査されます。例えば同じ場所で `sort(0)` を返すと、Ruby checker は目標型 `A` と一致しないため `MiniLean::Error` を返します。

`Goal#hypothesis(name)` は導入済みの仮定を名前で検索します。`Proof#solve!(term)` は tactic 拡張が候補を設定する入口です。tactic が式でない値を返した場合、goal を解かずに script が終わった場合、または同じ tactic 名を登録した場合は DSL の `MiniLean::Tactics::Error` になります。

## Ruby と公式 Lean の両方で確認する

```powershell
ruby examples/ruby_tactics.rb
ruby test/tactics_test.rb
```

example は Ruby で作った同じ恒等関数項を限定的な Lean 表記へ変換し、一時 `.lean` ファイルを `lean` で検査します。成功時は Lean が `rubyIdentity` の型を表示します。誤った tactic の項は先に Ruby checker が拒否します。この例の renderer は tactic DSL 全般の serializer ではなく、恒等関数に使う sort、Pi、lambda、変数、定数、適用だけを扱います。
