# 環境ヘッダーの照会

`mainModule`、`setMainModule`、`getModuleIdx?` は Lean 4.37.1 の `Lean.Environment` が持つモジュールヘッダー操作です。これらは `Kernel.Environment` ではなく、その上位にある `Lean.Environment` の API です。Ruby では `main_module`、`set_main_module`、`module_index_for_module` として扱います。

```mermaid
flowchart LR
  A["moduleNames 配列"] --> B["module_index_for_module(name)"]
  B --> C["添字、または nil"]
  D["set_main_module(name)"] --> E["新しい環境の枝"]
  E --> F["main_module"]
  D -.-> G["元の環境は保持"]
```

`module_index_for_module` が返す番号は `module_names` の添字です。存在しない名前は `nil` になります。`set_main_module` は新しい環境を返し、元の環境の `main_module` とモジュール一覧を保ちます。初期値は Lean の `Name.anonymous` に対応する `"[anonymous]"` です。

公式版との照合は `ruby tools/environment_header_probe.rb` で実行できます。[Lean probe](../tools/environment_header_probe.lean) が実際のインポート済み環境から main module と全モジュール名・添字を出力し、[Ruby 比較器](../tools/environment_header_probe.rb) が結果を照合します。Lean 4.37.1 のこの環境では 2,484 件のモジュール添字が一致し、`setMainModule` 後に元の main module が変わらないことも確認します。[Ruby の単体テスト](../test/environment_header_test.rb) は空の一覧、既知名、未知名、枝の独立性を確認します。
