param(
  [Parameter(Mandatory = $true)][string]$LeanSourceRoot,
  [Parameter(Mandatory = $true)][string]$LibcxxInclude
)

$ErrorActionPreference = "Stop"
$version = (lean --version | Out-String).Trim()
if ($version -notmatch "Lean \(version 4\.37\.1(?:[, )])") {
  throw "Lean 4.37.1 is required; found: $version"
}
$prefix = (lean --print-prefix).Trim()
$repo = Split-Path $PSScriptRoot
$tmp = Join-Path $repo "tmp"
$null = New-Item -ItemType Directory -Force $tmp
$mingwRoot = Split-Path (Split-Path (Get-Command g++).Source)
$gccRoot = Join-Path $mingwRoot "lib\gcc\x86_64-w64-mingw32"
$gccDir = Get-ChildItem $gccRoot -Directory | Sort-Object Name -Descending | Select-Object -First 1 -ExpandProperty FullName
if (-not $gccDir) { throw "GCC runtime directory not found below $gccRoot" }

Push-Location $repo
try {
  lean -c tmp/traversal_native.c tools/TraversalParity.lean
  if ($LASTEXITCODE -ne 0) { throw "lean -c failed ($LASTEXITCODE)" }
  leanc -c -x c tmp/traversal_native.c -o tmp/traversal_native_main.o
  if ($LASTEXITCODE -ne 0) { throw "C driver compile failed ($LASTEXITCODE)" }
  leanc -nostdinc++ -D_LIBCPP_ABI_VERSION=1 -D_LIBCPP_ABI_NAMESPACE=__1 `
    -I $LibcxxInclude -std=c++20 -I (Join-Path $LeanSourceRoot "src") `
    -I (Join-Path $prefix "include") -isystem (Join-Path $gccDir "include") `
    -isystem (Join-Path $mingwRoot "x86_64-w64-mingw32\include") `
    -isystem (Join-Path $mingwRoot "include") -c -x c++ tools/traversal_native.cpp `
    -o tmp/traversal_native_wrapper.o
  if ($LASTEXITCODE -ne 0) { throw "C++ wrapper compile failed ($LASTEXITCODE)" }

  $leanLibraries = @("libleancpp.a", "libLean.a", "libStd.a", "libInit.a", "libleanrt.a", "libcadical.a") |
    ForEach-Object { Join-Path $prefix "lib\lean\$_" }
  $runtimeLibraries = @("libc++.a", "libunwind.a", "libgmp.a") |
    ForEach-Object { Join-Path $prefix "lib\$_" }
  $otherLibraries = Get-ChildItem (Join-Path $prefix "lib") -Filter "*.a" |
    Where-Object Name -notin @("libc++.a", "libunwind.a", "libgmp.a") |
    ForEach-Object FullName
  $gccLibraries = Get-ChildItem $gccDir -Filter "*.a" |
    Where-Object Name -match "libgcc(_eh)?\.a" | ForEach-Object FullName
  $linkArgs = @("tmp/traversal_native_main.o", "tmp/traversal_native_wrapper.o", "-Wl,--start-group") +
    $leanLibraries + $runtimeLibraries + $otherLibraries + $gccLibraries +
    @("-Wl,--end-group", "-o", "tmp/traversal_native.exe")
  & leanc @linkArgs
  if ($LASTEXITCODE -ne 0) { throw "native traversal probe link failed ($LASTEXITCODE)" }
} finally {
  Pop-Location
}
