#!/usr/bin/env bash
# cvc5 with extra options from $VEIL_BENCH_CVC5_ARGS (used as SMT_CVC5_PATH by run_veil.py, so
# that our `smt` gets the cvc5 options Veil/lean-smt use without any change to our library).
exec "${VEIL_BENCH_CVC5:-cvc5}" ${VEIL_BENCH_CVC5_ARGS:-} "$@"
