import Smgmt
/-!
# `BitVec.toNat` and `BitVec.ofNat` with a non-literal value

`BitVec w` is native (`(_ BitVec w)`), but `x.toNat` was an uninterpreted function
`(declare-fun BitVec.toNat ((_ BitVec 8)) Int)` with only `≥ 0`: `x.toNat < 256` for `x : BitVec 8`
was `sat` (the counterexample check said the model is not a counterexample; `omega` proves it). Now
`x.toNat` is `(bv2nat x)` and `BitVec.ofNat w n`, `(n : BitVec w)` and `(OfNat.ofNat n : BitVec w)`
with a non-literal `n` are `((_ int2bv w) n)`; the instance route replays them (the certificate
route has no readings of bitvector operators; `auto` goes on to the instance route).
-/

set_option smt.checkSorts true

example (x : BitVec 8) : x.toNat < 256 := by smt
example (x : BitVec 32) (h : x.toNat < 100) : (x + 1).toNat = x.toNat + 1 := by smt
example (x : BitVec 8) (h : x.toNat ≥ 1) : (x - 1).toNat = x.toNat - 1 := by smt

set_option smt.reconstruction "instances" in
example (x : BitVec 8) : x.toNat < 256 := by smt
set_option smt.solver "z3" in
example (x : BitVec 32) (h : x.toNat < 100) : (x + 1).toNat = x.toNat + 1 := by smt

-- `BitVec.ofNat`, the cast, and `OfNat.ofNat` with a non-literal value
example (n : Nat) (h : n < 256) : (BitVec.ofNat 8 n).toNat = n := by smt
example (n : Nat) (h : n < 256) : (n : BitVec 8).toNat = n := by smt
example (n : Nat) (h : n < 256) : (OfNat.ofNat n : BitVec 8).toNat = n := by smt
example (x : BitVec 8) : BitVec.ofNat 8 x.toNat = x := by smt

-- false goals: kernel-checked counterexamples
/--
error: smt: the goal is false: kernel-checked counterexample
  x := 255
-/
#guard_msgs in
set_option smt.portfolio false in
example (x : BitVec 8) : x.toNat < 255 := by smt

/--
error: smt: the goal is false: kernel-checked counterexample
  n := 256
-/
#guard_msgs in
set_option smt.portfolio false in
example (n : Nat) : (n : BitVec 8).toNat = n := by smt
