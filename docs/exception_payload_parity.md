# 例外 payload と局所文脈

カーネルの例外はエラー種別だけでなく、失敗した環境、局所文脈、式、型も保持します。Ruby の `Error#kernel_arguments` は Lean 4.37.1 の `Kernel.Exception` のフィールド順で値を返します。ネストした束縛の中で失敗した場合、文脈の変数は外側から内側の順に並び、各型と let 値はその文脈にある自由変数を参照します。

```mermaid
flowchart TD
    A[ネストした束縛を検査] --> B[失敗位置の局所文脈を捕捉]
    B --> C[外側の束縛から FVarId を割り当て]
    C --> D[後続の型と値を FVarId で記録]
    B --> E[例外固有の式と型を記録]
    D --> F[Kernel.Exception fields]
    E --> F
    F --> G[Error#kernel_arguments]
```

## 照合した payload

直接比較は `Kernel.check` の結果を使い、次の例外フィールドを確認します。

- `appTypeMismatch`: 文脈、関数適用、関数型、実引数の型
- `letTypeMismatch`: 文脈、let 名、値の実際の型、宣言型
- `funExpected`: 文脈と関数として使われた式
- `typeExpected`: 文脈と型として使われた式
- `invalidProj`: 文脈と問題の射影式

`Nat.succ` の関数型は公式版と同じく `n` という束縛名を持ちます。束縛名は定義的等価性では無視されますが、例外 payload の式を構文まで比べるときは一致させます。

`ruby tools/exception_payload_parity_probe.rb` は `tools/ExceptionPayloadParity.lean` の直接結果と照合します。固定 Ruby 回帰は `ruby test/exception_payload_parity_test.rb` です。
