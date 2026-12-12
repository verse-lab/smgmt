#!/usr/bin/env bash
# veil-mini: a quick Veil benchmark for iterating on our tactic.
#
# Runs the VCs of bench/veil/mini_vcs.txt (v2: 83 VCs in 16 examples -- all 60 SMT VCs ours
# failed in the full 10 s run, plus 23 it proved: median-time and slowest ones,
# regression guards from v1 = bench/veil/mini_vcs_v1.txt) with every config; the other VCs of
# those examples get `sorry` before the solver step. Per-call solver limit $TIMEOUT s (default 10:
# `smt.timeout` for ours, `veil.smt.timeout` for lean-smt) instead of Veil's 60 s. Prints the
# summary table. ~10 min for ours (the critical path is Distributed_ReliableBroadcast, 21 VCs that
# take ~20 s each to fail; WORKERS=2 roughly halves it).
#
#   bench/veil/mini.sh                          # stock,leansmt-recon,ours,ours-trust
#   CONFIGS=ours,ours-trust bench/veil/mini.sh  # only ours (after re-snapshotting our library:
#                                               #   bench/veil/setup.sh snapshot)
#   MINI=bench/veil/mini_vcs_v1.txt bench/veil/mini.sh   # another VC list
#   TIMEOUT=20 OUT=/tmp/mini bench/veil/mini.sh "--cvc5-args=--finite-model-find"
# Requires bench/veil/setup.sh. Extra arguments go to run_veil.py. Failure triage of the result:
# bench/veil/triage.py (standalone repros with traces).
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
ROOT="$(cd "$HERE/../.." && pwd)"
OUT="${OUT:-$ROOT/bench-out/veil/mini/raw}"
CONFIGS="${CONFIGS:-stock,leansmt-recon,ours,ours-trust}"
TIMEOUT="${TIMEOUT:-10}"
WORKERS="${WORKERS:-1}"
MINI="${MINI:-$HERE/mini_vcs.txt}"
rm -rf "$OUT"; mkdir -p "$OUT"
python3 "$HERE/run_veil.py" --mini --only "$MINI" --smt-timeout "$TIMEOUT" --veil-timeout "$TIMEOUT" \
  --configs "$CONFIGS" --jobs 4 --workers "$WORKERS" --out "$OUT" "$@"
python3 "$HERE/report.py" --raw "$OUT" --out "$(dirname "$OUT")" --mini | awk '/^## SMT VCs \(/{p=1;print;next} /^## /{p=0} p'
echo "full summary: $(dirname "$OUT")/summary.md, per-VC: $(dirname "$OUT")/results.csv"
