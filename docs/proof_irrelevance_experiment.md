# 証明無関係性を別の checker で試す

Lean のカーネルでは、同じ命題 `P : Prop` の証明二つは定義的に等しいと扱います。この実験ではその比較だけを止めた `NoProofIrrelevanceChecker` を別クラスとして用意します。通常の `MiniLean::Checker` は変更しません。

```mermaid
flowchart LR
  A["同じ命題 P : Prop"] --> B["h1 : P"]
  A --> C["h2 : P"]
  B --> D{"どの checker で比べる？"}
  C --> D
  D -->|通常| E["証明無関係性で true"]
  D -->|実験 subclass| F["通常の構造比較へ続け false"]
  D -->|公式 Lean| G["rfl が受理される"]
```

## Ruby で同じ環境を比べる

```ruby
require_relative "../lib/no_proof_irrelevance_experiment"

standard = MiniLean::Checker.new
experiment = MiniLean::Experiments::NoProofIrrelevanceChecker.new

def declarations(checker)
  p = checker.declare("P", checker.sort(0))
  [checker.declare("h1", p), checker.declare("h2", p), p]
end

h1, h2, _p = declarations(standard)
x1, x2, p = declarations(experiment)

standard.equal_terms?(h1, h2)       # true
experiment.equal_terms?(x1, x2)    # false
experiment.check(x1, p)            # true
experiment.check(x2, p)            # true
```

実験 checker は証明を型検査し続けます。変えたのは、型が命題なら二つの証明を等しいとみなす `compare_proofs` の短絡だけです。各 checker は別インスタンスで、通常 checker のメソッドや比較結果は変わりません。

## 公式 Lean の観察

```lean
axiom P : Prop
axiom h1 : P
axiom h2 : P
example : h1 = h2 := rfl
```

`rfl` が受理されるのは、カーネルが `h1` と `h2` を定義的に等しいと判定するためです。`ruby examples/proof_irrelevance_experiment.rb` はこの Lean source を一時ファイルに書いて Lean 4.37.1 で検査します。出力は通常 checker `true`、実験 checker `false`、公式 Lean の `rfl` 受理を示します。

## 練習

`h1` と `h2` の型を別々の命題 `P` と `Q` にしたら、通常 checker と実験 checker は `equal_terms?` に何を返すでしょうか。実験 checker の変更が「異なる命題の証明を等しいとする規則」を足したのかどうかも考えてください。

### 解答

両 checker とも `false` を返します。証明無関係性は証明の型が命題であるだけでなく、両方の項の型が定義的に等しい場合に働きます。比較の `P` と `Q` が異なれば、通常 checker も等しいとは判断しません。実験 checker はこの短絡を取り除いただけで、新しい等式規則は加えていません。

## 実行

```powershell
ruby examples/proof_irrelevance_experiment.rb
ruby test/no_proof_irrelevance_experiment_test.rb
```

これは学習用の分岐です。通常 checker と公式 Lean の挙動を変更せず、実験 checker の結果を Lean の結果と同じだとは主張しません。
