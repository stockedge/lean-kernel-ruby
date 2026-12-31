# Ruby で読む Lean 4 のカーネル

`fun (A : Type) (x : A) => x` に `Nat` と `7` を渡すと、なぜ答えの型まで分かるのか。
Ruby の配列とパターンマッチで、証明項を検査する仕組みを追う教材です。

証明の検査には `theorem` または [add_decl_core(:theorem, ...)](lib/declaration.rb) を使ってください。[検査を省略する API](lib/trusted_import.rb) は入力を信頼するため、誤った証明も登録できます。

新しい教材を順番に試す場合は [学習ロードマップ](docs/learning_path.md) から始めてください。trace、tactic、elaboration、parser / REPL と小さな実験をまとめています。

空の環境から宣言を検査する場合は `MiniLean::Checker.new` を使います。
[Ruby tactic DSL](docs/ruby_tactics.md) では `intro` / `assumption` と利用者 tactic で証明項を組み立て、最後に Ruby checker と公式 Lean の両方で再検査します。
[別 checker で証明無関係性を試す実験](docs/proof_irrelevance_experiment.md) では標準の比較規則を変えず、証明比較だけを無効にした派生 checker と公式 Lean の観察を並べます。
[宣言検査から公式モジュールの再検査まで](docs/replay_path.md) では、`add_decl_core`、`infer`、`whnf`、
定義的等価性、`Budget`、`ModuleReplay` がつながる場所を図で追います。
[既存 export から宣言を再検査](docs/replay_existing_export.md) では `ModuleExport.read` を使い、export を作り直さずに `--only` の選択範囲か `--all` の artifact 全体を照合する方法を説明します。
[Ruby で作った宣言を Lean から import する手順](docs/olean.md) では、公式形式の `.olean` への保存と再検査を試せます。
[環境拡張の図解](docs/persistent_extensions.md) では、章番号を付けた教材を例に、公開範囲と import の関係を追います。
[型推論と型検査の照合](docs/type_checker_parity.md) では、公式 `infer_type` と `check` の違い、依存射影と Prop 消去を比較します。
[公式カーネル診断](docs/official_diagnostics.md) では、既存のRuby例外と公式 `Kernel.Exception` 表示を切り替えて読めます。
[帰納型のstuck判定と再帰子](docs/inductive_stuck.md) では、major premiseのWHNF、K再帰子、余剰引数を比較し、Lean 4.37.1の `Kernel.whnf` と6件を直接照合します。
[heartbeat境界の照合](docs/heartbeat_parity.md) では、共有let・定数展開・射影を含む型検査の消費量を公式Leanと比較します。
[弱頭簡約と計算予算の図解](docs/whnf_budget.md) では、同じ数値の 3 でも式の作り方で計算量が変わる理由を調べます。
[式ハッシュの照合](docs/expr_hash.md) と [予算付き式比較](docs/expr_equality_budgeted.md) では、Lean 4.37.1 の構文ハッシュ、共有による予算消費、三値比較を確認できます。
[局所文脈と自由変数](docs/local_context_parity.md)、[δ簡約と関数η](docs/delta_eta_parity.md)、[例外に含まれる情報](docs/exception_payload_parity.md)、[帰納型の例外に含まれる情報](docs/inductive_payload_parity.md) には、規則ごとの図と公式版との比較手順があります。
[組み込み宣言のメタデータ](docs/builtin_type_metadata.md) では依存先を含めて宣言を再検査し、[OLean 読み込み時の Options 往復検査](docs/persistent_extensions.md) では Lean の `DataValue` と Syntax を直接確認します。
[式の公開操作](docs/expr_public.md) では atomic / have / arrow、loose bvar、型注釈の処理を確認します。[式の置換と走査](docs/expr_traversal.md) は binders 内の深さ、枝刈り、共有ノードの訪問順を Lean と照合します。[Expr のキャッシュ済み判定](docs/expr_cache_predicates.md) は全 Expr tag の代表行列を C++ と比較し、[Expr のハッシュと等値比較](docs/expr_hash_equality.md) は metadata、構造化 Name、巨大 Nat を含む27件を直接照合します。
[宇宙レベルの補助 API](docs/level_helpers.md) では Lean 4.37.1 と25件の native 比較を行い、[宇宙レベル検査の順序](docs/level_validation.md) では `get_undef_param` を使う実際の宣言検査を確認します。[型検査エラーの先行順](docs/type_checker_diagnostics.md) は6件の例外種別と payload を Lean と照合します。
[型検査の各入口](docs/checker_surface.md) では universe parameter 付き `check`、Prop 判定、Sort の WHNF を C++ と比べます。[ネストした上限](docs/nested_limits.md) は heartbeat の累積と再帰深度の復元を図で説明します。
[カーネル内外のトレース登録一覧](docs/kernel_trace_inventory.md) は Lean 4.37.1 の登録箇所を分けて示し、[トレース設定と出力](docs/kernel_trace.md) は共通機構を C++ と比較します。[定数情報の追加](docs/environment_add.md) は宣言追加と信頼済み定数情報の再登録を説明し、射影・レコードη・添字付き再帰・Quot の計算を照合します。[PredTrans replay の循環検出調査](docs/replay_predtrans.md) には Std replay の失敗と進行中の再確認を分けて記録しています。
[再帰子の公開 helper](docs/recursor_helpers.md)、[局所文脈からの束縛構築](docs/local_ctx_binding.md)、[ConstantInfo の型別アクセサー](docs/constant_info_accessors.md) では、再帰子の計算境界、dead let を含む lambda / Pi 構築、C++ と Lean の値判定をそれぞれ追います。
[Name と macro scope](docs/local_context_parity.md#name-の構造と-macro-scope) では表示名を文字列分割せず、Lean と同じ Name 木で照合します。

| 図解 | 比較用スクリプト・検査 |
|---|---|
| [局所文脈](docs/local_context_parity.md) | [local_context_parity_probe.rb](tools/local_context_parity_probe.rb)、[回帰テスト](test/local_context_parity_test.rb) |
| [δ簡約と関数η](docs/delta_eta_parity.md) | [delta_eta_probe.rb](tools/delta_eta_probe.rb)、[回帰テスト](test/delta_eta_test.rb) |
| [例外に含まれる情報](docs/exception_payload_parity.md) | [exception_payload_parity_probe.rb](tools/exception_payload_parity_probe.rb)、[回帰テスト](test/exception_payload_parity_test.rb) |
| [帰納型の例外情報](docs/inductive_payload_parity.md) | [inductive_payload_parity_probe.rb](tools/inductive_payload_parity_probe.rb)、[回帰テスト](test/inductive_payload_parity_test.rb) |
| [組み込み宣言のメタデータ](docs/builtin_type_metadata.md) | [builtin_type_probe.rb](tools/builtin_type_probe.rb)、[回帰テスト](test/builtin_type_test.rb) |
| [式の公開操作](docs/expr_public.md) | [expr_public_probe.rb](tools/expr_public_probe.rb)、[C++ 比較](tools/expr_public_native_probe.rb)、[回帰テスト](test/expr_public_test.rb) |
| [式の置換と走査](docs/expr_traversal.md) | [traversal_parity_probe.rb](tools/traversal_parity_probe.rb)、[ネイティブ比較のビルド](tools/build_traversal_native.ps1)、[回帰テスト](test/expr_traversal_test.rb) |
| [型検査の各入口](docs/checker_surface.md) | [checker_surface_probe.rb](tools/checker_surface_probe.rb)、[回帰テスト](test/checker_surface_test.rb) |
| [ネストした上限](docs/nested_limits.md) | [回帰テスト](test/nested_budget_test.rb) |
| [再帰子の計算境界](docs/recursor_helpers.md) | [Lean との8件比較](tools/inductive_whnf_parity_probe.rb)、[回帰テスト](test/inductive_whnf_parity_test.rb) |
| [Name と macro scope](docs/local_context_parity.md#name-の構造と-macro-scope) | [local_context_slots_probe.rb](tools/local_context_slots_probe.rb)、[回帰テスト](test/local_context_parity_test.rb) |
| [読み込み時 Options の往復](docs/persistent_extensions.md) | [round_trip_import_options](tools/olean.rb)、[Lean Options の回帰テスト](test/persistent_extension_test.rb#L260) |
| [トレース登録一覧](docs/kernel_trace_inventory.md) / [設定と出力](docs/kernel_trace.md) | [Lean との19判定比較](tools/trace_parity_probe.rb)、[`ruby tools/trace_native_probe.rb`](tools/trace_native_probe.rb)：無効・遅延評価・有効・例外・入れ子後の復元を C++ と比較、[回帰テスト](test/trace_test.rb) |
| [環境への定数情報追加と再登録](docs/environment_add.md) | [公式 Lean の追加 API 比較](tools/environment_add_probe.rb)、[再生後の計算比較](tools/trusted_reimport_probe.rb)、[回帰テスト](test/environment_add_test.rb)、[再生回帰](test/trusted_reimport_test.rb) |
| [再帰子 helper](docs/recursor_helpers.md) | [K 判定比較](tools/def_eq_probe.rb)、[弱頭簡約比較](tools/inductive_whnf_parity_probe.rb)、[回帰テスト](test/inductive_whnf_parity_test.rb) |
| [局所文脈の束縛構築](docs/local_ctx_binding.md) | [Lean 比較](tools/LocalContextBinding.lean)、[回帰テスト](test/local_context_binding_test.rb) |
| [ConstantInfo アクセサー](docs/constant_info_accessors.md) | [Lean 比較](tools/info_probe.rb)、[回帰テスト](test/constant_info_accessors_test.rb) |

教材用の `MiniLean::Prelude.new` は [Nat.rec で定義した加算](docs/advanced.md#187-加算の再帰を式として読む) を登録します。
[公理だけの環境で証明の判定が変わる例](docs/advanced.md#186-加算の型だけでどこまで証明できるか) で違いを確認できます。

**[図解入門](docs/guide.md)** ・ **[帰納型と商型の図解](docs/advanced.md)** ・ [実装と検査の対応表](docs/coverage.md) ・ [カーネル機能群の監査](docs/kernel_parity_audit.md) ・ [公式テストの再現手順](docs/tests.md) ・ [Lean 公式の型理論解説](https://lean-lang.org/doc/reference/latest/The-Type-System/)

```mermaid
flowchart LR
  A["Lean のソース"] --> B["Lean 4 が暗黙引数を補い、証明項を生成"]
  B --> C["Export.lean が JSON に変換"]
  C --> D["Ruby の Checker"]
  E["Ruby で組み立てた項"] --> D
  D --> F["推論した型と宣言した型を比較"]
  F --> G["一致すれば登録"]
  F --> H["不一致なら例外"]
```

Ruby 版のコミット `2860167` と `efd1138` では、Lean 4.37.1 を使った `ruby tools/module_replay.rb Init --steps=2000000` が終了コード 0 でした。これは古いコミット時点の Init 再検査結果です。`2860167` の記録は69,422宣言 / 586モジュール、67,950件を検査、1,456件を生成済み、12件を前提、4件を組み込みとして扱い、再帰子616件 / 計算規則843件、コード生成名22,854件でした。後続変更の検証や全 Lean 環境の互換性を示すものではありません。Std の別対象ではコミット `23105a0` で `Lean.Order.PredTrans.instLawfulMonad` が `cyclic head reduction` により失敗しました。既存 Std export を使った対象を絞った再検査は後続の確認で終了コード0となり、選択対象と依存先98件を検査しました。[範囲と記録](docs/coverage.md#init-全体再検査)、[PredTrans 調査](docs/replay_predtrans.md)。

既存 Std export から `--from-export` で `Lean.Order.PredTrans.instLawfulMonad` と依存先を選んだ再検査は終了コード 0 でした（74 checked、19 generated、3 primitive、2 assumed）。これは選択対象だけの結果で、Std 全体の再検査ではありません。[コマンドと範囲](docs/replay_existing_export.md)。`MiniLean::Prelude.new` は読みやすい教材用環境です。公式 export を検査して作る環境は `ModuleReplay.checked_environment` で別に構築します。両者は用途と登録宣言が異なるため、教材用の結果を公式宣言の再検査結果として扱いません。

## まず Ruby だけで動かす

Ruby 3.2 以上を想定。動作確認には Ruby 4.0.10 を使いました。テストには minitest が必要です。

```sh
ruby tools/demo.rb
gem install minitest
ruby test/all.rb
```

デモでは各項の構造、型、計算結果を順に表示します。最後の `type` は `["const", "Nat", []]`、`whnf` は `["nat", 7]` になります。

`611ffcd` の再試行テストは seed `21437`、`MINILEAN_NATIVE_PROBES=1` で実行し、670 runs・3,888 assertions、失敗・エラー・skipなしでした。同じ checkout の `ruby tools/upstream.rb` も終了コード0でした。`a9c1e3d` では `test/module_replay_test.rb` が38 runs・374 assertionsで成功しました。また `Init.Prelude` の `--all` で得た2,351宣言の検査結果は、同じ宣言を2つの root 範囲に分けて検査した結果と一致しました。再帰子129件と計算規則159件は `--all` 実行で確認した件数です。広い `Init` / `Lean` / `Std` の全体 replay は進行中で、これらの検査から全環境の互換性は結論できません。[検証範囲と履歴](docs/coverage.md#確認済みの広い実行範囲)、[root 範囲の集約監査](docs/replay_existing_export.md#shard-群の厳密な集約監査)。

| 読む順序 | ファイル | 着目点 |
|---|---|---|
| 1 | [tools/demo.rb](tools/demo.rb) | 型も引数に渡せる |
| 2 | [lib/terms.rb](lib/terms.rb) | 変数の番号と置換 |
| 3 | [lib/checker.rb](lib/checker.rb) | 型推論と宣言の登録 |
| 4 | [lib/reduction.rb](lib/reduction.rb) | 計算すると一致する項 |
| 5 | [lib/prelude.rb](lib/prelude.rb) | 等式・部分型・自然数の型宣言 |
| 6 | [test/checker_test.rb](test/checker_test.rb) | 受理と拒否の境界 |

## 実装範囲

依存型と宇宙多相、帰納型からの再帰子生成、相互再帰、添字付き再帰、入れ子の基本例、依存射影、商型、証明無関係性、自然数演算などを Ruby で実行できます。

| 応用編 | ファイル | 読むときの問い |
|---|---|---|
| 宇宙 | [levels.rb](lib/levels.rb) | imax はどんなときに 0 になるか |
| 帰納型 | [inductive.rb](lib/inductive.rb) | どんな再帰を拒否するか |
| 再帰子 | [recursor.rb](lib/recursor.rb) | 帰納法の仮定をどこに足すか |
| 入れ子 | [nested.rb](lib/nested.rb) | Tree と List Tree をどう同時に処理するか |
| 商型 | [quotient.rb](lib/quotient.rb) | 代表元の選択によらないことをどう要求するか |

Lean 4.37.1 と curl があれば `ruby tools/upstream.rb` で公式の宣言や証明項と照合できます。公式の8ファイルから選んだ例、標準定数73個の型、教材用の Lean 宣言29件などを照合します。数値記法、加算、べき乗では Lean が選んだ型クラス辞書も Ruby で検査します。[試験の内訳](docs/tests.md)

固定幅整数の変換を学ぶには `ruby tools/checked_bitvec.rb` を実行してください。教材用の最小環境で仮定する剰余の上限を、公式の依存宣言から証明して検査します。[図解と検査範囲](docs/advanced.md#131-剰余がビット幅に収まる証明を検査する)

文字が32ビットに収まる証明は `ruby tools/checked_char.rb` で検査できます。教材用環境の5関数を公式の依存宣言で再検査し、公式の定義と比較します。[図解と検査手順](docs/advanced.md#公式の型で文字を組み立てる)

[組み込み名を持つ帰納型の宣言検査](docs/primitive_validation.md) では、`Nat` や `Bool` という名前だけでは帰納型の形が決まらず、通常の再帰子・構成子名の衝突検査が働くことを公式 Lean と比較します。

教育用実装です。非停止時の資源制限、等価性判定の探索戦略、heartbeat の計数単位などに公式版との差があります。`add_decl_without_checking` は信頼済み入力専用です。OLean の永続拡張データも同名 registration と schema を信頼します。[対応表と制限](docs/coverage.md)を確認してください。外部の証明の安全性を保証する用途には使えません。

## ライセンス

独自コードと教材は [0BSD](LICENSE) です。取得する Lean 公式テストはリポジトリに同梱しません。[上流のライセンス](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/LICENSE)をご確認ください。
