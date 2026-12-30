# 帰納型宣言の例外 payload

Lean 4.37.1 は帰納型のパラメータと添字を検査するとき、それらを `LocalContext` に開いてから結果型を調べます。結果型が型ではないと `typeExpected` 例外を返し、その例外には開いた局所文脈と問題の式が含まれます。

Ruby の帰納型検査も型を局所 placeholder で開きます。例外を外へ返す前に、パラメータと添字の型を局所文脈へ並べ、placeholder を正しい de Bruijn 位置に戻します。`DiagnosticScope` がそれらを FVar に置き換えるため、違反式が添字を参照する場合も同じローカルを指します。

```mermaid
flowchart TD
    A[帰納型のヘッダー] --> B[パラメータを開く]
    B --> C[依存する添字を開く]
    C --> D[結果が Sort か検査]
    D -->|不正| E[typeExpected: 式と LocalContext]
    E --> F[各型を外側から内側へ並べる]
    F --> G[placeholder を de Bruijn index に変換]
    G --> H[DiagnosticScope が FVar に変換]
    H --> I[kernel_arguments が Lean の順に返す]
```

## 直接比較

`ruby tools/inductive_payload_parity_probe.rb` は Lean の `Kernel.Environment.addDeclCore` と Ruby の `add_decl_core` を比較します。空・添字付き・依存パラメータ付きの不正結果型、二つ目のパラメータが一つ目に依存し添字もその一つ目に依存する例、局所変数で終わる結果型、不正コンストラクタ、負の出現、パラメータ不一致を検査します。後半の `other` 例外ではメッセージ文字列も照合します。

固定回帰は `ruby test/inductive_payload_parity_test.rb` です。
