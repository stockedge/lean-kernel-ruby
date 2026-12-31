# REPL で tactic script を実行する

`#prove` は surface syntax で目標型を書き、`:= by` の後ろに限られた tactic script を渡します。入力文字列を Ruby として評価せず、script parser が許可した tactic 名だけを registry から呼びます。

```text
#prove forall (A : Type) (x : A), A := by intro A; intro x; assumption
```

REPL の出力には完成した項と公式 Lean の検証状態が出ます。成功時の概形は次のとおりです。

```text
証明項: ["lam", ...]
公式 Lean 検証: 受理 (...)
```

```mermaid
flowchart TD
  A["目標を parser と elaborator に通す"] --> B["Proof が開いた goal を保持"]
  B --> C["by script が intro / assumption を適用"]
  C --> D["Proof#run が binder を閉じる"]
  D --> E{"Ruby Checker が完成項を検査"}
  E -->|受理| F["OfficialLeanVerifier を呼ぶ"]
  E -->|拒否| X["error を表示して REPL 継続"]
  F --> G["受理 / 拒否 / 利用不可を区別して表示"]
```

## 使える script

Tactic は `;` で区切ります。`intro A` は binder を `A` という名前で導入し、`intro A x` は複数 binder をその順に導入します。`assumption` は goal と同じ型の開いた仮定を使い、`assumption x` は名前が正確に `x` と一致する仮定だけを選びます。前方一致や部分一致はしません。追加 tactic は Ruby から登録できます。

```ruby
repl.register_tactic(:named) do |proof, name|
  proof.solve!(proof.goal.hypothesis(name))
end
```

script はこの registry の名前だけを呼び出せます。候補の証明項は `Proof#run` が閉じた後に Ruby checker で検査し、その検査を通った項だけを公式 verifier に渡します。外部 Lean の結果は `:accepted`、`:rejected`、`:unavailable` のいずれかとして保持します。

## 手元で試す

```sh
ruby examples/learning_repl.rb
ruby test/repl_proof_test.rb
```

REPL で次を入力します。

```text
#prove forall (A : Type) (x : A), A := by intro A; intro x; assumption
#prove forall (x : Nat), Nat := by intro x; assumption
```

### 練習

1. 最初の proof で `intro x` を省き、未解決 goal のエラーを読みます。
2. `assumption` を `assumption missing` に変え、指定した仮定名がない場合の回復を確かめます。次の `#check 3` は処理されます。
3. `register_tactic` で `named` を登録し、`intro x; named x` を試します。Ruby callback が誤った項を返しても、最終 checker が受理しないことを確認してください。
4. Lean が利用できない環境では `#prove` の Ruby 検査後も項が表示され、状態が `利用不可` になることを確認します。`拒否` と同じ結果として扱わないでください。

REPL が受理した項はこの checker と、表示された場合は公式 Lean 4.37.1 が検査した項です。tactic script がそのまま Lean の tactic language と互換になるわけではありません。
