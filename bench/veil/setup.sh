#!/usr/bin/env bash
# Set up the Veil evaluation workspace (bench/veil/veil).
#
#  1. clone Veil at the pinned commit (branch `bump-v4.37.0-rc1`: Veil main minus one commit,
#     ported by the Veil authors to Lean v4.37.0-rc1, our toolchain);
#  2. copy a snapshot of our library into the Veil workspace as `lean_lib Smgmt`, unchanged.
#     VeilBench imports `Smgmt.Core`: our tactic under the keyword `smgmt` only, so that `smt`
#     stays lean-smt's (which Veil imports); our trace classes are `smgmt.*` (lean-smt's are
#     `smt.*`), our options `smt.timeout`, `smt.trust`, … (lean-smt registers none);
#  3. add `lean_lib Smgmt` (native code, `precompileModules`) and `lean_lib VeilBench` (bench/veil/VeilBench.lean: the timing wrapper
#     and the result dump) to Veil's lakefile;
#  4. build, and check that our library and lean-smt coexist (bench/veil/Coexist.lean: Veil +
#     `Smgmt.Core`, both tactics).
#
#   bench/veil/setup.sh            # all steps
#   bench/veil/setup.sh snapshot   # only re-copy our library (steps 2-4), e.g. after Smgmt changed
#   ROOT=<other checkout> bench/veil/setup.sh snapshot   # ... from another checkout (worktree)
#   VEIL=<workspace> bench/veil/setup.sh snapshot        # ... into another copy of the workspace
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
ROOT="${ROOT:-$(cd "$HERE/../.." && pwd)}"  # the library snapshotted (override: ROOT=<checkout>)
VEIL="${VEIL:-$HERE/veil}"
VEIL_COMMIT=b14c7a61bb6fc2a39d8d5aef19337f3f751a1729

if [[ "${1:-}" != snapshot ]]; then
  if [[ ! -d "$VEIL/.git" ]]; then
    git clone https://github.com/verse-lab/veil "$VEIL"
  fi
  git -C "$VEIL" fetch -q origin bump-v4.37.0-rc1 || true
  git -C "$VEIL" checkout -q "$VEIL_COMMIT"
  # cap Veil's concurrent dischargers with VEIL_BENCH_WORKERS (default: all cores)
  git -C "$VEIL" apply --check "$HERE/veil-workers.patch" 2>/dev/null && git -C "$VEIL" apply "$HERE/veil-workers.patch"
fi

# lean-cvc5's FFI is compiled with the system clang and `-stdlib=libc++`; without libc++-dev
# installed, use headers extracted (not installed) from the distribution's package.
LIBCXX="$HERE/deps/libcxx/usr/lib/llvm-21/include/c++/v1"
if [[ ! -f "$LIBCXX/cstdint" ]]; then
  tmp="$(mktemp -d)"; ( cd "$tmp" && apt-get download libc++-21-dev libc++abi-21-dev )
  for f in "$tmp"/*.deb; do dpkg-deb -x "$f" "$HERE/deps/libcxx"; done; rm -rf "$tmp"
fi
export CPLUS_INCLUDE_PATH="$LIBCXX"

# --- 2. snapshot of our library
rm -rf "$VEIL/Smgmt" "$VEIL/Smgmt.lean"
cp -r "$ROOT/Smgmt" "$VEIL/Smgmt"
cp "$ROOT/Smgmt.lean" "$VEIL/Smgmt.lean"
# (an older snapshot renamed the clashing names; the library now has the `Smgmt.Core` entry point)
test -f "$VEIL/Smgmt/Core.lean"
( cd "$ROOT" && git rev-parse HEAD && git status --short Smgmt Smgmt.lean ) > "$VEIL/Smgmt/SNAPSHOT.txt"

# --- 3. lakefile + helper
cp "$HERE/VeilBench.lean" "$VEIL/VeilBench.lean"
if ! grep -q 'lean_lib Smgmt' "$VEIL/lakefile.lean"; then
  cat >> "$VEIL/lakefile.lean" <<'EOF'

-- smgmt evaluation (bench/veil/setup.sh): snapshot of our library + timing/dump helpers
lean_lib Smgmt
lean_lib VeilBench
EOF
fi
# our tactic as native code (`precompileModules`, as in our own lakefile; run_veil.py runs the
# files with `lake lean`, which loads it, while `lake env lean` would interpret it, several times
# slower). VeilBench imports Veil, which is not precompiled: it stays interpreted.
if ! grep -q 'lean_lib Smgmt where' "$VEIL/lakefile.lean"; then
  sed -i 's/^lean_lib Smgmt$/lean_lib Smgmt where\n  precompileModules := true/' "$VEIL/lakefile.lean"
fi
grep -q 'precompileModules := true$' "$VEIL/lakefile.lean"

# --- 4. build
cd "$VEIL"
lake build Veil Smgmt VeilBench
cp "$HERE/Coexist.lean" "$VEIL/SmgmtCoexist.lean"
lake lean SmgmtCoexist.lean
