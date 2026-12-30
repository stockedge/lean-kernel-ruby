# 宣言登録経路の安全性

Lean 4.37.1 の `Environment.addDeclCore` は、通常の定義と unsafe 定義で登録順を変えます。通常の safe / partial 定義は旧環境で型と本体を検査するため、自分自身を参照できません。unsafe 定義は旧環境でヘッダーを検査した後、仮登録した環境で本体を検査するため、再帰参照を使えます。unsafe 宣言の型は unsafe 参照を使えますが、safe / partial 宣言では拒否されます。

```mermaid
flowchart TD
    A[Declaration を受け取る] --> B{定義 safety}
    B -->|safe / partial| C[旧環境で型と本体を検査]
    C --> D{名前重複・型・本体は有効?}
    D -->|はい| E[宣言を登録]
    D -->|いいえ| F[登録せずエラー]
    B -->|unsafe| G[旧環境でヘッダーを検査]
    G --> H[unsafe 定義を仮登録]
    H --> I[仮登録環境で本体を検査]
    I --> J{本体は有効?}
    J -->|はい| E
    J -->|いいえ| F
```

相互定義では、空グループと safe グループは no-check 経路でも拒否されます。unsafe / partial グループは no-check 経路で登録できます。検査付き経路では安全性、宇宙パラメータ列、重複名を本体登録前に検査します。重複メンバーは検査付き経路で拒否されますが、no-check 経路では後の同名メンバーが登録値になります。通常の宣言名衝突も検査付き経路では拒否され、no-check 経路では置換されます。置換は新しい環境だけに反映され、元の環境は変わりません。

## 公式比較

`ruby tools/declaration_core_audit_probe.rb` は公式 Lean 4.37.1 と Ruby の結果を直接照合します。再帰参照、unsafe 型参照、相互定義の安全性、重複メンバー、既存名との衝突を検査し、差があれば失敗します。単独回帰は `ruby test/declaration_core_audit_test.rb` です。
