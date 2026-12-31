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

公式ソース: [`environment.h`](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/kernel/environment.h#L65-L98)、[`environment.cpp`](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/kernel/environment.cpp#L148-L154)、[`environment::add(declaration)`](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/kernel/environment.cpp#L275-L284)、[`Lean.Environment.add`](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/Lean/Environment.lean#L350-L352)、[`ConstMap.insert`](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/Lean/ConstMap.lean#L77-L80)、[`ConstantInfo` の8種類](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/Lean/Declaration.lean#L405-L415)。

## C++ の `add(constant_info)` 直接比較

`environment_add_probe.rb` は Lean の `ConstMap.insert` を Ruby と比較する。別に [`declaration_add_native.cpp`](../tools/declaration_add_native.cpp) の C++ 橋渡しから、private な `environment::add(constant_info)` が呼ぶ `lean_environment_add` を直接実行する。8種の既存情報が追加後に名前で見つかり、同じ情報を保つことを Ruby と照合する。型の妥当でない axiom / definition 情報については Ruby の未検査追加と保存を別に確認する。C++ の overload は [`environment.h:67`](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/kernel/environment.h#L67) で private、追加実装は [`environment.cpp:148-154`](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/kernel/environment.cpp#L148-L154) にある。

native 橋渡しは Lean 側の `@&` 引数を C++ の借用参照として受け取る。`object_ref::to_obj_arg()` が参照数を増やした値を `lean_environment_add` に渡し、返された新しい環境を Lean 側で受け取る。この所有権の受け渡しを守らないと、環境中の `ConstantInfo` を後で読む時に `lean_ctor_get` の範囲検査に失敗する。根拠は [`object_ref.h:20-44`](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/runtime/object_ref.h#L20-L44) と [`environment.cpp:152-154`](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/kernel/environment.cpp#L152-L154)。

```mermaid
flowchart LR
  A[Lean Kernel.Environment と ConstantInfo] --> B[C++ が使う lean_environment_add]
  B --> C[追加後に名前で検索]
  C --> D{保存された情報が入力と同一?}
  D -->|はい| E[成功を返す]
  D -->|いいえ| F[比較失敗]
  G[Ruby add_constant_info] --> H[8種を追加]
  H --> I[名前検索と情報全体を比較]
  G --> K[型の妥当でない2件も追加]
  K --> L[保存結果を確認]
  E --> J[Ruby の結果と照合]
  I --> J
```

```powershell
.\tools\build_declaration_add_native.ps1 -LeanSourceRoot (Join-Path $env:TEMP 'lean4-v4.37.1-typechecker-src') -LibcxxInclude (Join-Path $env:TEMP 'llvm-23.1.3-libcxx-headers/libcxx/include')
ruby tools/constant_info_add_probe.rb
ruby -Itest test/constant_info_add_test.rb
```

`test/constant_info_add_test.rb` は通常のテスト実行で Ruby 側の8種と、型が妥当でない2件の保存を確認する。C++ と Ruby の8種を比較するテストは、`MINILEAN_NATIVE_PROBES=1` を設定したときだけ実行する。

## 再登録後の計算

定数情報を map に入れただけでは、射影・η簡約・再帰子・商型の計算に必要な補助情報までは作られません。Ruby 側は帰納型と構成子の情報から補助表を組み直します。構造体の射影とη展開は「添字なし・再帰なし・構成子が一つ」で、対応する構成子情報もそろった場合だけ有効にします。複数構成子の型や構成子を axiom に置き換えた型には、古い射影やη規則を残しません。再帰子情報は、家族・構成子・再帰子のどの順で届いても再構築します。

```mermaid
flowchart TD
  I[帰納型情報] --> S{構成子は一つ?}
  C[構成子情報] --> V{所属が一致?}
  S -->|はい| V
  S -->|いいえ| X[射影とレコードηを消す]
  V -->|はい| P[射影表を組み立てる]
  V -->|はい / 添字なし・非再帰| R[完全なレコード情報を組み立てる]
  V -->|いいえ| X
  K[再帰子情報] --> M[家族と分岐規則から再帰表を組み立てる]
  I --> M
  C --> M
  Q[Quot 系の4定数情報] --> L[環境の初期化状態を保ったまま商型簡約]
```

[`TrustedReimport.lean`](../tools/TrustedReimport.lean) は構造体、添字付き再帰型、Quot を公式 Lean に定義し、`Kernel.Environment.replay` でそれらを再検査した環境上で `Kernel.whnf` を実行します。中立な構造体に対する再帰子のη簡約、構成子からの射影、添字付き再帰の計算、Quot.lift の計算を確認します。Ruby 側は同じ情報を正順・逆順で再登録し、4項目の結果を公式 Lean と比較します。

```powershell
ruby tools/trusted_reimport_probe.rb
ruby test/trusted_reimport_test.rb
```

テストではさらに、複数構成子の型では射影・η規則を作らないこと、構成子を別種の定数に置き換えた後に古い射影・η情報が残らないことを確認します。

再生の公式実装: [`Kernel.Environment.replay`](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/Lean/Replay.lean#L177-L204)。
