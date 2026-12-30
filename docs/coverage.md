# 実装と検査の対応表

[入門](guide.md) ｜ [応用](advanced.md) ｜ [カーネル機能群の監査](kernel_parity_audit.md) ｜ [検査経路](replay_path.md) ｜ [局所文脈](local_context_parity.md) ｜ [δ/η](delta_eta_parity.md) ｜ [例外情報](exception_payload_parity.md) ｜ [組み込み宣言](builtin_type_metadata.md) ｜ [再現手順](tests.md)

比較対象は Lean 4.37.1 の [src/kernel](https://github.com/leanprover/lean4/tree/6be762c4573d467cf3159beda61a8e74cc269a36/src/kernel)。この表の単位は学習する規則。関数ごとの互換性や公式テストの網羅率を示すものではない。[検査の流れ](replay_path.md) では Ruby の宣言登録と公式モジュール replay の位置関係を図示する。

[ModuleReplay](../tools/module_replay.rb) は指定した Init / Std / Lean モジュールと公式ローダーが返す依存先を読み、Ruby の checker で再構築します。一つの対象モジュールとその依存先を調べる仕組みで、Std や Lean 全体を再検査するものではありません。`MiniLean::Prelude.new` は手書きの教材用環境で、公式 export から検査して作る `ModuleReplay.checked_environment` とは別です。`Checker.new` の既定値は `lean_nat: true`。両引数が数値になる加算には組み込み演算を使い、それ以外の加算は登録された定義に従います。教材用 Prelude の加算は `Nat.rec` を使い、標準ライブラリの `Nat.brecOn` を使う定義とは展開後の形が異なります。教材の `whnf` と `equal_terms?` では加算を短く表示・比較するための処理を使います。

| 規則 | Ruby 側の入口 | 確認例 |
|---|---|---|
| Lean Expr の構文比較とキャッシュ共有 | [TermIndex](../lib/term_index.rb)、[Terms](../lib/terms.rb)、[ComparisonCache](../lib/comparison_cache.rb) | [Ruby回帰](../test/expr_equality_test.rb)、[公式版との比較用スクリプト](../tools/expr_equality_probe.rb)、[解説](expr_equality.md) |
| Lean Expr.Data.hash と Name / Level / literal のハッシュ | [ExprHash](../lib/expr_hash.rb) | [Lean 4.37.1 との比較用スクリプト](../tools/expr_hash_probe.rb)、[Ruby回帰](../test/expr_hash_test.rb)、[解説図](expr_hash.md) |
| 明示heartbeat中の循環展開と上限境界 | [KernelReduction](../lib/kernel_reduction.rb)、[Delta](../lib/delta.rb)、[Budget](../lib/resources.rb) | [Ruby回帰](../test/delta_heartbeat_test.rb)、[公式版との比較用スクリプト](../tools/delta_heartbeat_probe.rb)、[解説](delta_heartbeat.md) |
| δ hint の優先順・abbrev / opaque・関数 η | [Delta](../lib/delta.rb)、[Reduction](../lib/reduction.rb) | [公式版との比較用スクリプト](../tools/delta_eta_probe.rb)、[Ruby回帰](../test/delta_eta_test.rb)、[判定の図](delta_eta_parity.md) |
| 束縛変数・置換・変数捕獲の防止 | [Terms](../lib/terms.rb)、[binders](../lib/binders.rb) | [入門テスト](../test/checker_test.rb) |
| 自由変数 ID・局所定義・不正な射影の API ごとの扱い | [LocalContext](../lib/context.rb)、[infer](../lib/checker.rb) | [公式 Kernel API の比較用スクリプト](../tools/local_context_parity_probe.rb)、[Ruby回帰](../test/local_context_parity_test.rb)、[局所文脈の図](local_context_parity.md) |
| `Kernel.Exception` に含まれる環境・局所文脈・式・型 | [Error](../lib/diagnostics.rb) | [公式版との比較用スクリプト](../tools/exception_payload_parity_probe.rb)、[Ruby回帰](../test/exception_payload_parity_test.rb)、[例外情報の図](exception_payload_parity.md) |
| 宇宙変数・succ・max・imax | [Levels](../lib/levels.rb) | [多相恒等関数](../test/extended_test.rb) |
| OLean 往復時の宇宙パラメータ名と metadata 照合 | [Signature](../tools/signature.rb)、[ModuleReplay](../tools/module_replay.rb) | [同数の名前変更を拒否](../test/module_replay_test.rb)、[公式 OLean 往復](../test/olean_test.rb)、[図解](olean.md#宇宙パラメータ名を保って往復する) |
| 公式 export で生成された再帰子の宇宙レベル名 | [再帰子名の監査](../tools/recursor_level_audit.rb) | [JSONL 監査と負例](../test/recursor_level_audit_test.rb)、[Init export の確認](olean.md#宇宙パラメータ名を保って往復する) |
| 公式モジュールの宣言再検査とメタデータ | [ModuleReplay](../tools/module_replay.rb)、[ModuleEntry](../tools/ModuleEntry.lean) | [`Init.Prelude` と `Init.Core` の実行結果](#実測したモジュール再検査の範囲)、[検査の図解](replay_path.md) |
| 組み込み宣言19件の種類・安全性・展開ヒント・宇宙レベル・型・本体 | [ModuleReplay](../tools/module_replay.rb) | [依存先を含む再検査スクリプト](../tools/builtin_type_probe.rb)、[Ruby回帰](../test/builtin_type_test.rb)、[メタデータの図](builtin_type_metadata.md) |
| モジュール読込時の Lean Options 値 (Bool / String / Nat / Int / Name / Syntax) | [OLean オプション変換](../tools/olean.rb) | [Lean Options の直接往復テスト](../test/persistent_extension_test.rb#L260)、[拡張 callback の図](persistent_extensions.md) |
| トレースオプションの Boolean 判定、親設定の継承、出力と例外時の復元 | [MiniLean::Trace](../lib/trace.rb) | [Lean の19判定との直接比較](../tools/trace_parity_probe.rb)、[出力・例外の回帰テスト](../test/trace_test.rb)、[図解](kernel_trace.md)。標準エラー出力を Lean C++ と直接照合する試験は未実施。 |
| 公理・定義・定理・不透明定義・多相宣言 | [Environment](../lib/environment.rb) | [不透明性](../test/extended_test.rb) |
| `addDeclCore` の unsafe / partial 再帰と mutual 安全性 | [Declaration](../lib/declaration.rb)、[Environment](../lib/environment.rb) | [Lean 4.37.1 との比較用スクリプト](../tools/declaration_core_audit_probe.rb)、[Ruby回帰](../test/declaration_core_audit_test.rb)、[図解](declaration_core_audit.md) |
| 宣言登録の heartbeat 境界とキャンセル順序 | [Declaration](../lib/declaration.rb)、[Budget](../lib/resources.rb) | [300行の Lean 4.37.1 直接比較](../tools/declaration_add_probe.rb)、[Ruby回帰](../test/declaration_add_placement_test.rb)、[説明](declaration_add_heartbeat.md) |
| infer-only 型推論、λ/Π/let の構文・検査境界 | [kernel_infer_type](../lib/checker.rb)、[known_type](../lib/reduction.rb) | [infer-only の比較と入力例](infer_only.md)、[回帰テスト](../test/infer_only_test.rb) |
| partial・unsafe 相互定義の隔離 | [mutual](../lib/environment.rb) | [安全な宣言からの参照拒否](../test/boundary_test.rb) |
| 資源制限の深さ・メモリ・キャンセル・heartbeat順 | [Budget](../lib/resources.rb) | [低閾値の公式比較](../tools/resource_memory_probe.rb)、[注入計測器の単体テスト](../test/resource_memory_test.rb) |
| β・δ・ζ・ι、関数 η、証明無関係性 | [Reduction](../lib/reduction.rb) | [比較順と公式プローブ](definitional_equality.md)、[公式の証明項](tests.md) |
| 帰納型、相互帰納型、関数を経由した再帰、正値性、Prop の除去制限 | [Inductive](../lib/inductive.rb) | [受理と拒否](../test/extended_test.rb) |
| 帰納型の判定境界、相互 constructor と生成 recursor の名前衝突、unsafe の正値性 | [Inductive](../lib/inductive.rb)、[nested](../lib/nested.rb) | [Lean 4.37.1 公式比較](../test/inductive_validation_test.rb)、[比較入力](../tools/InductiveValidation.lean) |
| 帰納型ヘッダー失敗時の `typeExpected` と局所文脈 | [Inductive](../lib/inductive.rb)、[診断](../lib/diagnostics.rb) | [公式版との比較用スクリプト](../tools/inductive_payload_parity_probe.rb)、[Ruby回帰](../test/inductive_payload_parity_test.rb)、[例外情報の図](inductive_payload_parity.md) |
| 再帰子の型生成・添字付き再帰・K | [recursor](../lib/recursor.rb) | [添字](../test/boundary_test.rb)、[K](../test/context_test.rb) |
| 計算規則の型保存と入れ子の復元後の再検査 | [再帰子](../lib/recursor.rb)、[復元](../lib/nested.rb) | [誤った規則の拒否と環境の復元](../test/registration_test.rb) |
| 入れ子の型 | [nested_inductive](../lib/nested.rb) | [子のリストから葉を数える](../test/nested_test.rb) |
| 依存射影・添字付き型と再帰型の射影・構造体 η・フィールドのない単一構成子型 | [recursor](../lib/recursor.rb)、[Reduction](../lib/reduction.rb) | [Pack](../test/extended_test.rb)、[One](../test/context_test.rb)、[Prop からの射影](../test/diagnostic_test.rb) |
| 依存フィールドの置換・Prop 消去・入れ子 / 相互再帰子 | [公式版との比較図](dependent_projection_matrix.md) | [Ruby固定期待値テスト](../test/dependent_projection_matrix_test.rb)、[Kernel API 比較用スクリプト](../tools/dependent_projection_matrix_probe.rb) |
| 宣言の一括登録・相互帰納型の除去先・宇宙引数の命名 | [Inductive](../lib/inductive.rb)、[recursor](../lib/recursor.rb) | [公式との比較](../tools/Parameters.lean)、[中断と復元](../test/registration_test.rb) |
| 商型の生成・持ち上げ・帰納法 | [Quotient](../lib/quotient.rb) | [登録条件](../tools/Quotient.lean)、[Lean の入力例](../tools/Cases.lean)、[整合性の拒否](../test/extended_test.rb) |
| 商型 major premise の停滞判定と WHNF | [quotient_is_stuck](../lib/quotient.rb) | [公式 C++ probe](../tools/quotient_stuck_probe.rb)、[Ruby 回帰試験](../test/quotient_stuck_test.rb)、[説明図](quotient_stuck.md) |
| 予算付き・通常の式比較で加算する heartbeat | [ExprEqualityHeartbeat](../lib/expr_equality_heartbeat.rb)、[BudgetedExprEquality](../lib/budgeted_expr_equality.rb)、[Budget](../lib/resources.rb) | [native C++ との比較用スクリプト](../tools/heartbeat_accounting_probe.rb)、[ビルド](../tools/build_heartbeat_accounting_native.ps1)、[Ruby 回帰](../test/heartbeat_accounting_test.rb)、[計数図](heartbeat_accounting.md) |
| Nat 算術・ビット演算・比較、文字列リテラル | [Primitives](../lib/primitives.rb) | [組み込み名の宣言検査](primitive_validation.md)、[数値境界と Unicode](../test/boundary_test.rb) |

## 実測したモジュール再検査の範囲

Lean 4.37.1 の既定 toolchain で確認した対象です。`Init.Prelude` と `Init.Core` は、公式 export と
その依存先から得た宣言を Ruby 側で再検査し、`compare_metadata` も通しました。

| 対象 | 再検査結果 | 生成された再帰子 |
|---|---:|---:|
| `Init.Prelude` | 個別検査2,051 / 生成285 / 組み込み4 / 前提11; 計2,351 | 再帰子129個、計算規則159個 |
| `Init.Core` | 個別検査4,040 / 生成437 / 組み込み4 / 前提12; 計4,493 | 再帰子199個、計算規則241個 |

表の合計には個別検査した宣言のほか、生成済み宣言、組み込み宣言、前提として扱った宣言も含みます。成功は指定した公式 export と依存先の再検査が完了したという意味です。`MiniLean::Prelude.new` の教材用宣言はこの結果に数えていません。`ModuleReplay.checked_environment` は選んだ roots と許可した公理を使って検査済み環境を作る API で、対象を指定しない標準ライブラリ全体の環境ではありません。

別に、既存の Init 全体 export に [`recursor_level_audit`](../tools/recursor_level_audit.rb) を適用し、614 個の帰納型と616個の再帰子の宇宙レベル列を照合しました。添字付き帰納型57個、入れ子型1個、新しい宇宙名の衝突293件を含み、不一致はありませんでした。この監査が確かめるのは再帰子名と宇宙レベルの使い方だけで、証明項を再検査した結果ではありません。これらの個別結果から標準ライブラリ全体の再検査や完全な互換性は結論できません。

## 公式版との違い

- **帰納型**　正値性の検査では各 Π の手前で別名を展開する。共通パラメータの型は定義的等価性で比較し、戻り値の引数には同じ変数を要求する。添字付きの容器と相互帰納型の容器に対応する。親側が相互帰納型の場合も inductive にまとめて渡せる。各親のパラメータを開き、登録済みの容器を外側から探索する。
- **等価性**　K 規則の添字比較には局所文脈を渡して定義的等価性を検査する。自然数の共通の加算分をまとめて取り除く。[遅延展開](../lib/delta.rb) は展開ヒント、射影の先行簡約、引数比較の失敗記録を扱う。[比較キャッシュ](../lib/comparison_cache.rb) は成功した項のペアを左右どちらの順でも再利用する。関数適用の型と弱頭正規形も局所文脈と組にして保存し、[TermIndex](../lib/term_index.rb) で部分式の構造に番号を割り当てる。Ruby では最上位の check または equal_terms? を終えると記録を破棄する。公式と異なる判定や停止性の差が生じ得る。
- **環境**　mutual は partial と unsafe の型と本体を検査し、安全な宣言から隔離する。両方の本体を保存し、参照可能な区分の検査中に展開する。展開回数の上限は Ruby 独自のものである。[OLean の読み書き](olean.md) は公式 Lean 4.37.1 のランタイムを使い、保存時に公式カーネルが宣言を再検査する。Ruby の read は公式 loader から得たモジュールを Ruby checker で replay する。対象は明示したモジュールと依存 closure であり、全 Std / Lean の replay ではない。[永続拡張](persistent_extensions.md) は登録名で復元する Ruby 用の JSON 記録に対応。任意の Lean 拡張や Ruby によるメタプログラム用 IR の実行は未対応。[ImportGraph](../lib/import_graph.rb) は複数の import からモジュール別の公開範囲を計算し、内部と公開側で検索結果を切り替える。extend_environment でメモリ上の環境を分岐できる。[診断](../lib/diagnostics.rb) は例外の種類に応じて環境、局所文脈、式を kernel_arguments で返す。第83節参照。識別子の内部表現やエラー全文の表示は公式と異なる。[資源制限](../lib/resources.rb) は深さ・ステップ数・中断を扱うが、ハートビートの計数単位は異なる。定理の証明は通常の照会では隠れ、弱頭簡約では展開される。再検査スクリプトは dumpDecl から公理、定理、不透明宣言、定義を区別して取り込み、定義の展開ヒントを引き継ぐ。
- **リテラル**　[String と ByteArray](../lib/strings.rb) の射影と UTF-8 の証拠を扱う。[固定幅整数と Char](../lib/fixed_width.rb) は BitVec、Fin まで射影できる。教材用環境では剰余の上限に関する補題を信頼する。文字の妥当性の証明は [第130章](advanced.md) の方法で構築する。文字リストの符号化は [List.rec による定義](../lib/list_operations.rb) と [1文字の符号化](../lib/strings.rb) で行う。分岐は [Decidable と ite](../lib/decisions.rb) で構築する。未確定の 1 文字を符号化する弱頭正規形は、束縛変数の表示名を除き、演算の辞書と注釈を含む式全体を[公式版と照合する](../tools/utf8_probe.rb)。参照先の全定義の一致は未確認。[自然数のサイズ](../lib/nat_size.rb) は Lean 4.37.1 の64ビット環境を対象に、入力・演算結果・べき乗と左シフトの上界を検査する。公式との比較は [34件の境界テスト](../tools/NatSize.lean) を参照。
- **信頼境界**　Prelude の公理、局所文脈と配列の整形式性を信頼する。`add_decl_core` は宣言を検査するが、`add_decl_without_checking` は公式 no-check API に合わせた信頼済み import 用であり、誤った証明も格納できる。`kernel_check` と `kernel_whnf` は環境から取り出した結果を複製する。直接登録する教材用メソッドに渡した項や、内部の infer・whnf で返った項は書き換えないこと。Ruby の永続拡張はファイルの登録名と同じ process-local factory を必要とする。Lean bridge の拡張 payload は登録名で `unsafeCast` するため、同じ名前と型 schema を持つ信頼済み OLean が前提である。任意の外部入力を安全に処理する仕組みや健全性証明はない。
- **入力と対象範囲**　Ruby 側の入口は項と宣言。Lean ソースからの構文解析・elaboration は Lean が担当する。`.olean` は公式 loader で読み込み、Ruby replay は指定対象の依存 closure に限る。既知の Init targets の成功や recursor name audit から、全 Std / Lean の再検査・完全 parity は結論できない。

## 公式実装を読む順番

1. [level.cpp](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/kernel/level.cpp) で宇宙レベルの操作を見る。
2. [type_checker.cpp](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/kernel/type_checker.cpp) の whnf と is_def_eq_core を Ruby の同じ役割のメソッドと比較する。
3. [inductive.cpp](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/kernel/inductive.cpp) で再帰引数、K 規則、入れ子の展開を確認する。
4. [quot.cpp](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/kernel/quot.cpp) では Quot、mk、lift、ind の四つを探す。Quot.sound は別に置かれた公理で、計算規則を追加しない。
