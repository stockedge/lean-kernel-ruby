# 環境へ定数情報を加える

Lean 4.37.1 の `environment.h` は `add(declaration, check = true)` を公開しています。検査を有効にすると、宣言の名前・宇宙引数・型・本体を kernel で確認します。`check = false` はその検査を省きます。実装では、どちらも `ConstantInfo` を作って環境に追加します。

```mermaid
flowchart TD
  A[Declaration] --> B{add declaration}
  B -->|check = true| C[宣言を検査]
  B -->|check = false| D[検査を省略]
  C -->|受理| E[ConstantInfo を作る]
  D --> E
  E --> F[名前をキーにして constants map へ insert]
  G[ConstantInfo を直接 insert] --> F
  C -->|不正な宣言| X[追加を拒否]
  F --> H[新しい環境を返す]
```

`environment.cpp` の `environment::add(constant_info)` は `lean_environment_add` を呼びます。Lean 側の `Kernel.Environment.add` は `{ env with constants := env.constants.insert cinfo.name cinfo }` だけを行います。この C++ 関数は private なので、比較では本体と同じ `ConstMap.insert` の式を Lean から呼びます。この入口は `ConstantInfo` の種類や付帯情報を検査せず、同名なら新しい情報で置き換えます。元の環境はそのままです。`ConstantInfo` は公理・定義・定理・opaque・Quot・帰納型・構成子・再帰子の8種類を持ちます。

[`EnvironmentAdd.lean`](../tools/EnvironmentAdd.lean) は公式 Lean の `addDeclCore` / `addDeclWithoutChecking` と `ConstMap.insert` を直接呼びます。`ConstMap.insert` は `environment::add(constant_info)` の本体が使う式そのものです。Ruby の比較側は、型不正・本体不一致・重複宇宙名・名前衝突を含む5宣言について検査あり / なしを比べ、8種類すべてを挿入した後の名前・型・本体・付帯情報、同名の二段階置換、元の map の保持も照合します。合計50行です。

Ruby の [`add_constant_info`](../lib/trusted_import.rb) は同じ置換と環境の複製を行い、8種類の情報を保存します。型検査は行わないため、呼び出し元が渡した情報を信頼する入口です。通常の `add_decl_core` は引き続き検査を行います。直接追加した枝は別環境として扱われ、元の環境での通常登録に影響しません。

```powershell
ruby tools/environment_add_probe.rb
ruby test/environment_add_test.rb
```

公式ソース: [`environment.h`](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/kernel/environment.h#L65-L98)、[`environment.cpp`](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/kernel/environment.cpp#L148-L154)、[`environment::add(declaration)`](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/kernel/environment.cpp#L275-L284)、[`Lean.Environment.add`](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/lean/Lean/Environment.lean#L350-L352)、[`ConstMap.insert`](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/lean/Lean/ConstMap.lean#L77-L80)、[`ConstantInfo` の8種類](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/lean/Lean/Declaration.lean#L405-L415)。
