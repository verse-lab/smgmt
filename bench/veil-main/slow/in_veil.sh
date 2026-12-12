#!/bin/bash
# Reference times inside Veil for the goals of vcs.txt (Veil main, smgmt 64e070e as `veil.smt.backend`),
# on a quiet machine, one example at a time:
#  only/  the selected VCs only (`--wrap --only`; the other VCs get `sorry`), LEAN_NUM_THREADS=4
#  full/  two whole examples (all VCs, 4 discharger threads), as in the 10 s run
set -e
cd "$(dirname "$0")/../../.."
OUT=bench-out/veil-main/slow
wait_quiet() {
  while pgrep -f "[b]road(2)?\.py|[r]un_veil|[b]ench/run\.py|[i]so(_rev)?\.py|[r]un_slow\.py" >/dev/null \
      || [ "$(pgrep -f '[b]in/lean |^cvc5|^z3|[l]ake build' | wc -l)" -ge 2 ]; do sleep 10; done
}
for rep in 1 2; do
  for c in smgmt leansmt-recon; do
    wait_quiet
    python3 bench/veil-main/run.py --configs $c --jobs 1 --threads 4 --veil-timeout 10 --wrap \
      --only bench/veil-main/slow/only.txt --out $OUT/in-veil-only-$rep
  done
done
for c in smgmt leansmt-recon; do
  wait_quiet
  python3 bench/veil-main/run.py --configs $c --jobs 1 --threads 4 --veil-timeout 10 \
    --filter Examples_Distributed_ReliableBroadcast,Examples_Ivy_NOPaxos --out $OUT/in-veil-full
done
