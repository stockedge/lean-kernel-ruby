# 型検査入口の比較

Lean 4.37.1 の `type_checker` には、同じ式を受け取っても目的の違う入口があります。Ruby 側にも入口を分け、universe parameter の検査、Prop 判定、Sort の簡約を短い式で確認できます。

```text
式 ── check(e) ──────────────── 宣言済み universe 名の一覧を問わない
  └─ check(e, level names) ──── 一覧外の universe parameter を拒否

式 ── is_prop(e) ── e の型を推論 ── Sort の universe が正規化後に 0 か
式 ── ensure_sort(e) ───────── WHNF が Sort かを調べ、その Sort を返す
```

## Ruby の使い方

```ruby
require_relative "lib/prelude"

kernel = MiniLean::Prelude.new
term = ["sort", :u]
kernel.kernel_check(term)                         # check(e) 相当
kernel.kernel_check_with_level_params(term, [:u]) # check(e, [`u]) 相当
kernel.kernel_is_prop?(["const", "Nat", []])     # false
kernel.kernel_ensure_sort(["sort", 0])            # ["sort", 0]
```

`kernel_check_with_level_params` は指定した名前以外の universe parameter を拒否します。通常の `kernel_check` は単独式の検査なので、式中の名前を宣言一覧と照合しません。

`kernel_is_prop?` は項が命題型かを調べます。閉じた証明項を受け取る API ではありません。`Nat.zero` の型は `Nat` であり Sort ではないため、`is_prop` は型エラーになります。`imax 1 0` のように構文上ゼロではない level も、正規化してゼロになるなら Prop と判定します。

`kernel_ensure_sort` は入力自体を WHNF にし、結果が Sort ならその Sort 式を返します。`SortAlias` のような定義は展開しますが、`Nat` のような定数は Sort ではないため拒否します。

## 直接比較

Lean 4.37.1 の `lean::type_checker::check`、`is_prop`、`ensure_sort` を C++ から呼ぶ probe は既定テストから分離しています。公式ヘッダーには `check(e, lparams)` と `check(e)` の別 overload があり、後者は未宣言 universe parameter を無視する実装です。出典は [`type_checker.h`](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/kernel/type_checker.h#L136-L168)、判定本体は [`type_checker.cpp`](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/kernel/type_checker.cpp#L352-L371) です。

```powershell
$LeanSourceRoot = '<Lean 4.37.1 source tree>'
$LibcxxInclude = '<matching libc++ headers>'
./tools/build_checker_surface_native.ps1 -LeanSourceRoot $LeanSourceRoot -LibcxxInclude $LibcxxInclude
ruby tools/checker_surface_probe.rb
```

固定行列は、既定 check と明示 parameter list 4 通り、型不正 application、通常 / imax-zero 命題、Sort 直値・定義で隠した Sort・非 Sort を含みます。Ruby 回帰は [`checker_surface_test.rb`](../test/checker_surface_test.rb) で走ります。
