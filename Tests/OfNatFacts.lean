import Smgmt
/-!
# Facts about `OfNat.ofNat n` with a non-literal `n`

`UInt32.toNat_ofNat : (OfNat.ofNat n : UInt32).toNat = n % 2 ^ 32` (likewise `UInt8/16/64`) was
dropped: "cannot translate `OfNat.ofNat n`: implicit/type argument depends on a bound variable"
(the instance `UInt32.instOfNat n` contains `n`), so `smt` knew nothing about the literals of
these types (lean-zip's masks and shift amounts). An `OfNat.ofNat` with a non-literal value is
now translated with its instance unfolded (`UInt32.ofNat n`), and each literal of the problem
whose instance unfolds to the same function gets the proved link `(255 : UInt32) = UInt32.ofNat
255` (by `rfl`; `addOfNatLinks`). Both routes replay it.
-/

set_option smt.portfolio false

example : (255 : UInt32).toNat = 255 := by smt only [UInt32.toNat_ofNat]
example : (300 : UInt8).toNat = 44 := by smt only [UInt8.toNat_ofNat]
example : (70000 : UInt16).toNat = 4464 := by smt only [UInt16.toNat_ofNat]
example : (5 : UInt64).toNat = 5 := by smt only [UInt64.toNat_ofNat]

set_option smt.reconstruction "proof" in
example : (255 : UInt32).toNat = 255 := by smt only [UInt32.toNat_ofNat]
set_option smt.reconstruction "instances" in
example : (255 : UInt32).toNat = 255 := by smt only [UInt32.toNat_ofNat]

-- lean-zip: a mask after a shift
set_option smt.reconstruction "proof" in
example (w : UInt32) : ((w >>> 16) &&& 0x7FFF).toNat < 65536 := by
  smt [UInt32.toNat_and, UInt32.toNat_shiftRight, UInt32.toNat_ofNat, Nat.and_le_right]
set_option smt.reconstruction "instances" in
example (w : UInt32) : ((w >>> 16) &&& 0x7FFF).toNat < 65536 := by
  smt [UInt32.toNat_and, UInt32.toNat_shiftRight, UInt32.toNat_ofNat, Nat.and_le_right]

-- `Nat` and `Int` with a non-literal value: the instance unfolds to the value itself / `Int.ofNat`
example (f : Nat → Nat) (h : ∀ n : Nat, f (@OfNat.ofNat Nat n (instOfNatNat n)) = n) : f 3 = 3 := by
  smt
example (f : Int → Int) (h : ∀ n : Nat, f (@OfNat.ofNat Int n _) = 1) : f 3 = 1 := by
  smt
