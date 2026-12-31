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

## テキストの tactic script

ブロックの代わりに、許可したコマンドだけを書く文字列も使えます。`Script` は入力をセミコロンで分け、コマンド名と引数を registry で検索します。文字列を Ruby として評価したり、入力された名前を Ruby の method として呼び出したりしません。

```ruby
require_relative "../lib/tactic_script"

registry = MiniLean::Tactics::Registry.default
proof = MiniLean::Tactics::Proof.new(checker, goal, tactics: registry)
term = MiniLean::Tactics::Script.new(registry).run(
  proof,
  "intro A x; exact x"
)
```

`intro A x` は `intro A`、続いて `intro x` を行います。`exact x` は Lean 風の tactic として、名前 `x` の開いた仮定を候補にします。`assumption` は目標型に一致する仮定を自動選択します。`assumption x` はこの Ruby 教材の拡張で、指定名を選びます。名前が存在しない場合や、その仮定の型が目標と合わない場合はエラーです。コマンドは `;` で区切り、引数は空白で分けます。

```mermaid
flowchart LR
  A["intro A x"] --> B["registry の intro を順に実行"]
  B --> C["exact x"]
  C --> D["仮定 x を候補にする"]
  D --> E["Proof#run が λ で閉じる"]
  E --> F{"Checker#check"}
  F -->|受理| G[検査済み term]
  F -->|拒否| H[エラー]
```

追加 tactic は Ruby 側で明示的に登録します。script の引数は文字列として callback に渡ります。

```ruby
registry.register(:use_hypothesis) do |proof_state, name|
  proof_state.solve!(proof_state.goal.hypothesis(name))
end

term = MiniLean::Tactics::Script.new(registry).run(
  MiniLean::Tactics::Proof.new(checker, goal, tactics: registry),
  "intro A x; use_hypothesis x"
)
```

未登録コマンド、空のコマンド、引数の数が違う `exact` や `assumption`、不正な token は拒否します。`user` は Ruby callable が必要なので text script からは呼び出せません。登録 tactic の引数個数エラーも `Tactics::Error` になり、REPL は次の行を処理できます。登録 tactic が誤った項を返しても、最終的な checker 検査を通らない限り term は返りません。

`exact x` と `assumption` は、仮定の型と goal 型をカーネルの definitional equality で比較します。比較時は導入済みの局所変数を Π binder で閉じるため、依存する型の中でも簡約を使えます。たとえば `x : Nat` で goal が `(fun (T : Type) => T) Nat` の場合、両者の型は一致します。

observer block を渡すと、各 tactic invocation の前後を記録できます。複数名を渡した `intro A x` は binder ごとに一つの event を出します。event hash と Goal snapshot は immutable で、shadowing した局所変数の同一性も event 間で保たれます。

```ruby
events = []
term = MiniLean::Tactics::Script.new(registry).run(proof, "intro A x; exact x") do |event|
  events << event
end
events.each { |event| p [event[:command], event[:before], event[:after], event[:error]] }
```

解決した command では `after` が `nil` です。失敗した command も event を出し、`error` に immutable なメッセージを入れてから例外を再送出します。

## Ruby と公式 Lean の両方で確認する

```powershell
ruby examples/ruby_tactics.rb
ruby test/tactics_test.rb
ruby test/tactic_script_test.rb
```

`Proof#verify` は省略可能です。`run` は常に Ruby checker で完成項を検査します。`verify` はその項と目標型をもう一度 Ruby checker に渡してから、既存の `OfficialLeanVerifier` に JSON として送ります。返る `Result#status` は `:accepted`、`:rejected`、`:unavailable` のどれかです。`unavailable` は Lean 4.37.1 が見つからない場合や bridge が構造化結果を返さない場合です。どの status でも Ruby 側の `run` を省略できません。

```ruby
proof = MiniLean::Tactics::Proof.new(checker, goal)
term = proof.run do
  intro("A")
  intro("x")
  user { |open_goal| open_goal.hypothesis("x") }
end

official_result = proof.verify
puts official_result.status # :accepted, :rejected, or :unavailable
```

example は tactic が作った `proof.term` と元の `goal` をそのまま verifier に渡します。別に書いた Lean source や期待式を検査しているわけではありません。悪い tactic の候補は `run` 内の Ruby check で拒否され、`verify` には進みません。完成後に利用者が term を変更した場合も、`verify` は JSON bridge を呼ぶ前に Ruby checker で再確認します。

## 練習

恒等関数の proof を `proof` に保存した後、Lean が PATH にない環境を模して次を実行してください。返る status と、その意味を説明してください。

```ruby
result = proof.verify(
  verifier: MiniLean::OfficialLeanVerifier.new(lean_command: "no-such-lean")
)
puts result.status
```

### 解答

status は `:unavailable` です。proof は先に `run` で Ruby checker を通っていますが、公式 Lean による照合は行えませんでした。これは `:rejected` とは異なり、Lean が項を検査して不合格にした意味ではありません。Lean 4.37.1 が使える環境では同じ identity proof が `:accepted` になります。
