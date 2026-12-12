/-
Cross-evaluation suite: problems extracted from the competitors' OWN test suites (format: see the
top of bench/problems.lean; run with `python3 bench/run.py --problems bench/xeval_problems.lean`).

* `lsmt_*` (categories `leansmt-tests-*`): every `example`/`theorem` of lean-smt's `Test/` directory
  (bench/leansmt/.lake/packages/smt/Test, `no_mathlib` branch) that is closed by an `smt` call and is
  in the shared scope (Prop/Bool, Int, Nat, EUF, quantifiers, abstract types, inductive datatypes).
  Skipped: BitVec/, Real/, Rat/, String/, linarith.lean Real instances, Reconstruction/ (tests of
  reconstruction tactics, no `smt` call), Solver/, EqnDef/, Playground/, Concretize/, false
  statements (`smt +model` counterexample tests: Bool/Prop Assoc/Comm, Nat/NeqZero), `smt_show`
  tests, Unit/Int abs examples (custom translator), Auto.lean group/set examples (Mathlib).
  Hints: lean-smt passes only local hypotheses (`[h, ...]`, `[*]`), so hints are empty except
  definitions marked `@[smt_normalize]` and the term hints of Examples/Demo.lean. Subgoals of
  `induction`/`have` blocks are extracted one problem per `smt` call.
* `gt_*` (categories `grind-tests-*`): sampled from Lean's own grind tests (tag v4.37.0-rc1,
  tests/elab/grind_*.lean, fetched as data) by the script described in the cross-eval report:
  plain `grind`/`grind [..]`/`grind only [..]` proofs of in-scope statements; preamble = all
  preceding declarations of the source file (theorems turned into axioms, `#guard_msgs`/traces/
  `set_option`s dropped, `attribute [grind]`s kept so grind sees its native setup); hints = the
  `grind [..]` arguments plus all names given grind attributes before the example.
  Source file and line in `@note`.
  Dropped after `--elab-check`-style per-group check (v4.37 core, v4.37+Smgmt, v4.36+Smt):
    gt_exfalso_L2: goal is data (Nat → Nat), not a Prop
    gt_13655_L45: preamble theorem with `haveI ... :=` in its type not split
    gt_9856_L29: preamble instance defined `where ... := sorry` dropped
    gt_constProp_L81: name resolution of `find?` differs outside the original namespace context
    gt_cutsat_auto_L86: goal is data, not a Prop
    gt_cutsat_eq_1_L74: preamble theorem re-proof from axiom failed (anonymous binders)
    gt_primes_L42: statement uses anonymous-constructor binder syntax not parsed by the extractor
    gt_usr_L54: needed lemma `fthm` is declared under #guard_msgs (expected error) and was dropped
  Known extraction artifacts (grind fails on them only because of the translation; kept, since
  the same hint list is given to all tools): gt_16037_L47, gt_getLast_dropLast_L8 (grind-only
  modifiers `→`/`=`/`cases` dropped from hints), gt_intro_simp_target_L43, gt_split_forall_imp_L48
  (`@[grind norm]` lemmas re-passed as E-matching hints), gt_bintree_L65 (lemma from a `where`
  block lost), gt_ematch1_L193 (lemma declared under `#guard_msgs` dropped).
-/

-- ===================================================================== lean-smt Test/ preambles

-- @preamble lsmtpre_nat_max
def Nat.max' (x y : Nat) : Nat := if x ≤ y then y else x
-- @end

-- @preamble lsmtpre_binders
def curryAdd : Int → Int → Int := HAdd.hAdd
def partCurryAdd (a : Int) : Int → Int := HAdd.hAdd a
set_option linter.unusedVariables false in
def mismatchNamesAdd : ∀ (a b : Int), Int := fun c d => c + d
-- @end

-- @preamble lsmtpre_dvd_bool
opaque lsmt_dvd : Int → Int → Bool
-- @end

-- @preamble lsmtpre_dvd_prop
opaque lsmt_dvdP : Int → Int → Prop
-- @end

-- @preamble lsmtpre_demo
axiom lsmt_assoc {G : Type} (op : G → G → G) : ∀ a b c, op a (op b c) = op (op a b) c
axiom lsmt_inverse {G : Type} (op : G → G → G) (inv : G → G) (e : G) : ∀ a, op (inv a) a = e
axiom lsmt_ident {G : Type} (op : G → G → G) (e : G) : ∀ a, op e a = a
axiom lsmt_inverse' {G : Type} (op : G → G → G) (inv : G → G) (e : G) : ∀ a, op a (inv a) = e
-- @end

-- @preamble lsmtpre_color
inductive LsmtColor where
  | red
  | green
  | blue
-- @end

-- @preamble lsmtpre_mynat
inductive mynat where
 | zero
 | succ (n : mynat)

def mynat.add : mynat → mynat → mynat
 | m, .zero => m
 | m, .succ n => .succ (add m n)

inductive mynat' where
 | zero
 | succ :  mynat' → mynat' → mynat'
-- @end

-- ===================================================================== lean-smt Test/Bool

-- @problem lsmt_bool_addition
-- @category leansmt-tests-prop
-- @note lean-smt Test/Bool/Addition.lean
(p q : Bool) : p → p || q
-- @end

-- @problem lsmt_bool_out_arity_5
-- @category leansmt-tests-euf
-- @note lean-smt Test/Bool/Arity6.lean (smt [h, hab])
{α : Type} [Nonempty α] (r : α → α → α → α → α → Bool) (a b : α)
    (h : ∀ x y z u v, r x y z u v = true → x ≠ y) (hab : r a b a b a = true) : a ≠ b
-- @end

-- @problem lsmt_bool_out_arity_6
-- @category leansmt-tests-euf
-- @note lean-smt Test/Bool/Arity6.lean (smt [h, hab])
{α : Type} [Nonempty α] (r : α → α → α → α → α → α → Bool) (a b : α)
    (h : ∀ x y z u v w, r x y z u v w = true → x ≠ y) (hab : r a b a b a b = true) : a ≠ b
-- @end

-- @problem lsmt_bool_in_arity_5
-- @category leansmt-tests-euf
-- @note lean-smt Test/Bool/Arity6.lean (smt [h])
{α : Type} [Nonempty α] (f : α → α → α → α → Bool → α) (a : α)
    (h : ∀ x y z u (b : Bool), f x y z u b = x) : f a a a a true = a
-- @end

-- @problem lsmt_bool_in_arity_6
-- @category leansmt-tests-euf
-- @note lean-smt Test/Bool/Arity6.lean (smt [h])
{α : Type} [Nonempty α] (f : α → α → α → α → α → Bool → α) (a : α)
    (h : ∀ x y z u v (b : Bool), f x y z u v b = x) : f a a a a a true = a
-- @end

-- @problem lsmt_bool_cong
-- @category leansmt-tests-euf
-- @note lean-smt Test/Bool/Cong.lean
(p q : Bool) (f : Bool → Bool) : p == q → f p == f q
-- @end

-- @problem lsmt_bool_conjunction
-- @category leansmt-tests-prop
-- @note lean-smt Test/Bool/Conjunction.lean
(p q : Bool) : p → q → p && q
-- @end

-- @problem lsmt_bool_disj_syll
-- @category leansmt-tests-prop
-- @note lean-smt Test/Bool/DisjunctiveSyllogism.lean
(p q : Bool) : p || q → !p → q
-- @end

-- @problem lsmt_bool_exists
-- @category leansmt-tests-prop
-- @note lean-smt Test/Bool/Exists'.lean
: ∃ p : Bool, p
-- @end

-- @problem lsmt_bool_falsum
-- @category leansmt-tests-prop
-- @note lean-smt Test/Bool/Falsum.lean
: !false
-- @end

-- @problem lsmt_bool_hyp_syll
-- @category leansmt-tests-prop
-- @note lean-smt Test/Bool/HypotheticalSyllogism.lean
(p q r : Bool) : (p → q) → (q → r) → p → r
-- @end

-- @problem lsmt_bool_modus_ponens
-- @category leansmt-tests-prop
-- @note lean-smt Test/Bool/ModusPonens.lean
(p q : Bool) : p → (p → q) → q
-- @end

-- @problem lsmt_bool_modus_ponens2
-- @category leansmt-tests-prop
-- @note lean-smt Test/Bool/ModusPonens'.lean (smt [hp, hpq])
(p q : Bool) (hp : p) (hpq : p → q) : q
-- @end

-- @problem lsmt_bool_modus_tollens
-- @category leansmt-tests-prop
-- @note lean-smt Test/Bool/ModusTollens.lean
(p q : Bool) : !q → (p → q) → !p
-- @end

-- @problem lsmt_bool_prop_ext
-- @category leansmt-tests-prop
-- @note lean-smt Test/Bool/PropExt.lean
(p q : Bool) : (p ↔ q) → p == q
-- @end

-- @problem lsmt_bool_refl
-- @category leansmt-tests-prop
-- @note lean-smt Test/Bool/Refl.lean
(p : Bool) : p == p
-- @end

-- @problem lsmt_bool_resolution
-- @category leansmt-tests-prop
-- @note lean-smt Test/Bool/Resolution.lean
(p q r : Bool) : p || q → !p || r → q || r
-- @end

-- @problem lsmt_bool_simplification
-- @category leansmt-tests-prop
-- @note lean-smt Test/Bool/Simplification.lean
(p q : Bool) : p && q → p
-- @end

-- @problem lsmt_bool_symm
-- @category leansmt-tests-prop
-- @note lean-smt Test/Bool/Symm.lean
(p q : Bool) : p == q → q == p
-- @end

-- @problem lsmt_bool_trans
-- @category leansmt-tests-prop
-- @note lean-smt Test/Bool/Trans.lean
(p q r : Bool) : p == q → q == r → p == r
-- @end

-- @problem lsmt_bool_triv2
-- @category leansmt-tests-prop
-- @note lean-smt Test/Bool/Triv''.lean
(p : Bool) : !p → !p
-- @end

-- @problem lsmt_bool_triv1
-- @category leansmt-tests-prop
-- @note lean-smt Test/Bool/Triv'.lean
: ∀ p : Bool, ∀ _ : p, p
-- @end

-- @problem lsmt_bool_triv
-- @category leansmt-tests-prop
-- @note lean-smt Test/Bool/Triv.lean
(p : Bool) : p → p
-- @end

-- @problem lsmt_bool_verum
-- @category leansmt-tests-prop
-- @note lean-smt Test/Bool/Verum.lean
: true
-- @end

-- ===================================================================== lean-smt Test/Prop

-- @problem lsmt_prop_addition
-- @category leansmt-tests-prop
-- @note lean-smt Test/Prop/Addition.lean
(p q : Prop) : p → p ∨ q
-- @end

-- @problem lsmt_prop_cong
-- @category leansmt-tests-euf
-- @note lean-smt Test/Prop/Cong.lean
(p q : Prop) (f : Prop → Prop) : p = q → f p = f q
-- @end

-- @problem lsmt_prop_conjunction
-- @category leansmt-tests-prop
-- @note lean-smt Test/Prop/Conjunction.lean
(p q : Prop) : p → q → p ∧ q
-- @end

-- @problem lsmt_prop_disj_syll
-- @category leansmt-tests-prop
-- @note lean-smt Test/Prop/DisjunctiveSyllogism.lean
(p q : Prop) : p ∨ q → ¬p → q
-- @end

-- @problem lsmt_prop_exists
-- @category leansmt-tests-prop
-- @note lean-smt Test/Prop/Exists'.lean
: ∃ p : Prop, p
-- @end

-- @problem lsmt_prop_falsum
-- @category leansmt-tests-prop
-- @note lean-smt Test/Prop/Falsum.lean
: ¬False
-- @end

-- @problem lsmt_prop_hyp_syll
-- @category leansmt-tests-prop
-- @note lean-smt Test/Prop/HypotheticalSyllogism.lean
(p q r : Prop) : (p → q) → (q → r) → p → r
-- @end

-- @problem lsmt_prop_iff
-- @category leansmt-tests-quant
-- @note lean-smt Test/Prop/Iff.lean (section variable node inlined; smt [h])
{node : Type} [Nonempty node] (a : node → Prop) (h : ∀ n, a n ↔ a n) : ∀ n, a n ↔ a n
-- @end

-- @problem lsmt_prop_modus_ponens
-- @category leansmt-tests-prop
-- @note lean-smt Test/Prop/ModusPonens.lean (smt [hp, hpq] / smt [*])
(p q : Prop) (hp : p) (hpq : p → q) : q
-- @end

-- @problem lsmt_prop_modus_ponens2
-- @category leansmt-tests-prop
-- @note lean-smt Test/Prop/ModusPonens'.lean
(p q : Prop) : p → (p → q) → q
-- @end

-- @problem lsmt_prop_modus_tollens
-- @category leansmt-tests-prop
-- @note lean-smt Test/Prop/ModusTollens.lean
(p q : Prop) : ¬q → (p → q) → ¬p
-- @end

-- @problem lsmt_prop_prop_ext
-- @category leansmt-tests-prop
-- @note lean-smt Test/Prop/PropExt.lean
(p q : Prop) : (p ↔ q) → p = q
-- @end

-- @problem lsmt_prop_refl
-- @category leansmt-tests-prop
-- @note lean-smt Test/Prop/Refl.lean
(p : Prop) : p = p
-- @end

-- @problem lsmt_prop_resolution
-- @category leansmt-tests-prop
-- @note lean-smt Test/Prop/Resolution.lean
(p q r : Prop) : p ∨ q → ¬p ∨ r → q ∨ r
-- @end

-- @problem lsmt_prop_simplification
-- @category leansmt-tests-prop
-- @note lean-smt Test/Prop/Simplification.lean
(p q : Prop) : p ∧ q → p
-- @end

-- @problem lsmt_prop_symm
-- @category leansmt-tests-prop
-- @note lean-smt Test/Prop/Symm.lean
(p q : Prop) : p = q → q = p
-- @end

-- @problem lsmt_prop_trans
-- @category leansmt-tests-prop
-- @note lean-smt Test/Prop/Trans.lean
(p q r : Prop) : p = q → q = r → p = r
-- @end

-- @problem lsmt_prop_triv2
-- @category leansmt-tests-prop
-- @note lean-smt Test/Prop/Triv''.lean
(p : Prop) : ¬p → ¬p
-- @end

-- @problem lsmt_prop_triv1
-- @category leansmt-tests-prop
-- @note lean-smt Test/Prop/Triv'.lean
: ∀ p : Prop, p → p
-- @end

-- @problem lsmt_prop_triv
-- @category leansmt-tests-prop
-- @note lean-smt Test/Prop/Triv.lean
(p : Prop) : p → p
-- @end

-- @problem lsmt_prop_verum
-- @category leansmt-tests-prop
-- @note lean-smt Test/Prop/Verum.lean
: True
-- @end

-- ===================================================================== lean-smt Test/Nat

-- @problem lsmt_nat_cong
-- @category leansmt-tests-euf
-- @note lean-smt Test/Nat/Cong.lean
(x y : Nat) (f : Nat → Nat) : x = y → f x = f y
-- @end

-- @problem lsmt_nat_exists2
-- @category leansmt-tests-arith
-- @note lean-smt Test/Nat/Exists''.lean
: ∃ x : Nat, x ≥ 0
-- @end

-- @problem lsmt_nat_exists1
-- @category leansmt-tests-arith
-- @note lean-smt Test/Nat/Exists'.lean
: ∃ x : Nat, x = 1
-- @end

-- @problem lsmt_nat_forall1
-- @category leansmt-tests-arith
-- @note lean-smt Test/Nat/Forall'.lean
: ∀ x : Nat, x ≥ 0
-- @end

-- @problem lsmt_nat_max_ge
-- @category leansmt-tests-arith
-- @uses lsmtpre_nat_max
-- @lemmas Nat.max'
-- @note lean-smt Test/Nat/Max.lean (@[smt_normalize] def -> hint; after `intro x y`)
: ∀ x y : Nat, x ≤ Nat.max' x y ∧ y ≤ Nat.max' x y
-- @end

-- @problem lsmt_nat_succ_neq_zero
-- @category leansmt-tests-arith
-- @note lean-smt Test/Nat/NeqZero.lean
: ∀ (x : Nat), x + 1 ≠ 0
-- @end

-- @problem lsmt_nat_triv1
-- @category leansmt-tests-arith
-- @note lean-smt Test/Nat/Triv'.lean
: 0 + 1 = 1
-- @end

-- @problem lsmt_nat_triv
-- @category leansmt-tests-arith
-- @note lean-smt Test/Nat/Triv.lean
: Nat.zero + Nat.succ Nat.zero = Nat.succ Nat.zero
-- @end

-- @problem lsmt_nat_zero_sub
-- @category leansmt-tests-arith
-- @note lean-smt Test/Nat/ZeroSub.lean
(x : Nat) : 0 - x = 0
-- @end

-- @problem lsmt_nat_zero_sub_succ
-- @category leansmt-tests-arith
-- @note lean-smt Test/Nat/ZeroSub'.lean (succ case of the induction, smt [ih])
(x : Nat) (ih : 0 - x = 0) : 0 - (x + 1) = 0
-- @end

-- ===================================================================== lean-smt Test/Int

-- @problem lsmt_int_mod_lt
-- @category leansmt-tests-arith
-- @note lean-smt Test/Int/Arith.lean (smt [h])
(n m : Int) (h : 0 < m) : n % m < m
-- @end

-- @problem lsmt_int_distrib
-- @category leansmt-tests-nonlinear
-- @note lean-smt Test/Int/Arith.lean
(n m k l : Int) : (n - m) * k + l = n*k - m*k + l
-- @end

-- @problem lsmt_int_add_le_add
-- @category leansmt-tests-arith
-- @note lean-smt Test/Int/Arith.lean (smt [hN, hK])
(n m k l : Int) (hN : n ≤ m) (hK : k ≤ l) : n + k ≤ m + l
-- @end

-- @problem lsmt_int_curry_add
-- @category leansmt-tests-arith
-- @uses lsmtpre_binders
-- @lemmas curryAdd
-- @note lean-smt Test/Int/Binders.lean (@[smt_normalize] def -> hint)
(a b : Int) : curryAdd a b = curryAdd b a
-- @end

-- @problem lsmt_int_part_curry_add
-- @category leansmt-tests-arith
-- @uses lsmtpre_binders
-- @lemmas partCurryAdd
-- @note lean-smt Test/Int/Binders.lean (@[smt_normalize] def -> hint)
(a b : Int) : partCurryAdd a b = partCurryAdd b a
-- @end

-- @problem lsmt_int_let_curry_add
-- @category leansmt-tests-arith
-- @note lean-smt Test/Int/Binders.lean (smt +mono)
(a b : Int)
    : let partCurryAdd' := fun a => HAdd.hAdd a;
    partCurryAdd' a b = partCurryAdd' b a
-- @end

-- @problem lsmt_int_mismatch_names_add
-- @category leansmt-tests-arith
-- @uses lsmtpre_binders
-- @lemmas mismatchNamesAdd
-- @note lean-smt Test/Int/Binders.lean (@[smt_normalize] def -> hint)
(a b : Int) : mismatchNamesAdd a b = mismatchNamesAdd b a
-- @end

-- @problem lsmt_int_cong
-- @category leansmt-tests-euf
-- @note lean-smt Test/Int/Cong.lean
(x y : Int) (f : Int → Int) : x = y → f x = f y
-- @end

-- @problem lsmt_int_dvd_1
-- @category leansmt-tests-quant
-- @uses lsmtpre_dvd_bool
-- @note lean-smt Test/Int/Dvd.lean (1st smt call: smt +mono [h1, h2, dvdax]; opaque dvd renamed)
(a b c d e : Int)
    (dvdax : ∀ x y z, lsmt_dvd x y → lsmt_dvd y z → lsmt_dvd x z)
    (h1 : lsmt_dvd a b) (h2 : lsmt_dvd b c) (h3 : lsmt_dvd c d) (h4 : lsmt_dvd d e) :
  lsmt_dvd a c
-- @end

-- @problem lsmt_int_dvd_3
-- @category leansmt-tests-quant
-- @uses lsmtpre_dvd_bool
-- @note lean-smt Test/Int/Dvd.lean (3rd smt call: smt +mono [h5, h6, dvdax])
(a b c d e : Int)
    (dvdax : ∀ x y z, lsmt_dvd x y → lsmt_dvd y z → lsmt_dvd x z)
    (h5 : lsmt_dvd a c) (h6 : lsmt_dvd c e) :
  lsmt_dvd a e
-- @end

-- @problem lsmt_int_dvd_chain
-- @category leansmt-tests-quant
-- @uses lsmtpre_dvd_bool
-- @note lean-smt Test/Int/Dvd.lean (whole example in one call)
(a b c d e : Int)
    (dvdax : ∀ x y z, lsmt_dvd x y → lsmt_dvd y z → lsmt_dvd x z)
    (h1 : lsmt_dvd a b) (h2 : lsmt_dvd b c) (h3 : lsmt_dvd c d) (h4 : lsmt_dvd d e) :
  lsmt_dvd a e
-- @end

-- @problem lsmt_int_dvd_timeout
-- @category leansmt-tests-quant
-- @uses lsmtpre_dvd_prop
-- @note lean-smt Test/Int/DvdTimeout.lean (smt [dvdax, h1, h2, h3])
(a b c d : Int)
    (dvdax : ∀ x y z, lsmt_dvdP x y → lsmt_dvdP x z → lsmt_dvdP x (y + z))
    (h1 : lsmt_dvdP a b) (h2 : lsmt_dvdP a c) (h3 : lsmt_dvdP a d)
  : lsmt_dvdP a (b + c + d)
-- @end

-- @problem lsmt_int_forall_exists
-- @category leansmt-tests-quant
-- @note lean-smt Test/Int/ForallExists.lean
: ∀ x : Nat, ∃ y : Int, x ≤ y
-- @end

-- @problem lsmt_int_let_goal
-- @category leansmt-tests-euf
-- @note lean-smt Test/Int/Let.lean (smt +mono [h])
(f : Int → Int) (h : f 10 = 10) : let y := 10; f y = 10
-- @end

-- @problem lsmt_int_let_hyp
-- @category leansmt-tests-euf
-- @note lean-smt Test/Int/Let.lean (smt +mono [h])
(f : Int → Int) (h : let y := 10; f y = 10) : f 10 = 10
-- @end

-- @problem lsmt_int_neg
-- @category leansmt-tests-arith
-- @note lean-smt Test/Int/Neg.lean
(x : Int) : - -x = x
-- @end

-- ===================================================================== lean-smt Test/Int/linarith.lean

-- @problem lsmt_lin_prop
-- @category leansmt-tests-prop
-- @note lean-smt Test/Int/linarith.lean
{p q : Prop} : p ∧ q → p
-- @end

-- @problem lsmt_lin_nl_sign1
-- @category leansmt-tests-nonlinear
-- @note lean-smt Test/Int/linarith.lean
(a b : Int) : b < 0 → a > 0 → b * (- 2)  * a * b* b * (- 3) * a * a < 0
-- @end

-- @problem lsmt_lin_nl_sign2
-- @category leansmt-tests-nonlinear
-- @note lean-smt Test/Int/linarith.lean (smt [hb, ha])
(a b : Int) (hb : b < 0) (ha : a < 0) : b * (- 2)  * a *  b * (- 3) * a * a < 0
-- @end

-- @problem lsmt_lin_euf_le
-- @category leansmt-tests-euf
-- @note lean-smt Test/Int/linarith.lean
{x y : Int} {f : Int → Int} : ¬(x ≤ y ∧ y ≤ x ∧ ¬f x = f y)
-- @end

-- @problem lsmt_lin_prop_hyps
-- @category leansmt-tests-prop
-- @note lean-smt Test/Int/linarith.lean (smt [hp, hq, hr])
{p q r : Prop} (hp : ¬p) (hq : ¬q) (hr : r) : ¬(p ∨ q ∨ ¬r)
-- @end

-- @problem lsmt_lin_prop_ac
-- @category leansmt-tests-prop
-- @note lean-smt Test/Int/linarith.lean
{p q r : Prop} : ((p ∧ q) ∧ r) = (r ∧ True ∧ q ∧ p ∧ p)
-- @end

-- @problem lsmt_lin_lt_asymm
-- @category leansmt-tests-arith
-- @note lean-smt Test/Int/linarith.lean (smt [h, w])
{a b : Int} (h : a < b) (w : b < a) : False
-- @end

-- @problem lsmt_lin_nl_hyps
-- @category leansmt-tests-nonlinear
-- @note lean-smt Test/Int/linarith.lean (smt [ha, hb, hc', h₁, hc, w, h₂])
{a b c : Int}
    (ha : a < 0)
    (hb : ¬b = 0)
    (hc' : c = 0)
    (h₁ : (1 - a) * (b * b) ≤ 0)
    (hc : (0 : Int) ≤ 0)
    (w : -(a * -b * -b + b * -b + 0) = (1 - a) * (b * b))
    (h₂ : (1 - a) * (b * b) ≤ 0) :
    0 < 1 - a
-- @end

-- @problem lsmt_lin_subst
-- @category leansmt-tests-arith
-- @note lean-smt Test/Int/linarith.lean (smt [h1, h2, h3])
(e b c a v0 v1 : Int) (h1 : v0 = 5*a) (h2 : v1 = 3*b)
    (h3 : v0 + v1 + c = 10) : v0 + 5 + (v1 - 3) + (c - 2) = 10
-- @end

-- @problem lsmt_lin_consts
-- @category leansmt-tests-arith
-- @note lean-smt Test/Int/linarith.lean (smt [h, g, _k, l])
(h : (1 : Int) < 0) (g : ¬ (37 : Int) < 42) (_k : True) (l : (-7 : Int) < 5): (3 : Int) < 7
-- @end

-- @problem lsmt_lin_nl_factor
-- @category leansmt-tests-nonlinear
-- @note lean-smt Test/Int/linarith.lean (smt [h])
(u v r s t : Int) (h : 0 < u*(t*v + t*r + s)) : 0 < (t*(r + v) + s)*3*u
-- @end

-- @problem lsmt_lin_nl_scale1
-- @category leansmt-tests-nonlinear
-- @note lean-smt Test/Int/linarith.lean (smt [h])
(A B : Int) (h : 0 < 3 * A * B) : 0 < 8*A*B
-- @end

-- @problem lsmt_lin_nl_scale2
-- @category leansmt-tests-nonlinear
-- @note lean-smt Test/Int/linarith.lean (smt [h])
(A B : Int) (h : 0 < 8 * A * B) : 0 < A*B
-- @end

-- @problem lsmt_lin_nl_scale3
-- @category leansmt-tests-nonlinear
-- @note lean-smt Test/Int/linarith.lean (smt [h])
(A B : Int) (h : 0 < A * B) : 0 < A*8*B
-- @end

-- @problem lsmt_lin_nl_scale4
-- @category leansmt-tests-nonlinear
-- @note lean-smt Test/Int/linarith.lean (smt [h])
(A B : Int) (h : 0 < A * B) : 0 < 8*A*B
-- @end

-- @problem lsmt_lin_fm1
-- @category leansmt-tests-arith
-- @note lean-smt Test/Int/linarith.lean (smt [h1, h2, h3])
(x y z : Int) (h1 : 2*x < 3*y) (h2 : -4*x + 2*z < 0) (h3 : 12*y - 4* z < 0) : False
-- @end

-- @problem lsmt_lin_fm2
-- @category leansmt-tests-arith
-- @note lean-smt Test/Int/linarith.lean (smt [h1, h2, h3]; extra nonlinear hyp)
(x y z : Int) (h1 : 2*x < 3*y) (h2 : -4*x + 2*z < 0) (h3 : x*y < 5) (h3 : 12*y - 4* z < 0) :
    False
-- @end

-- @problem lsmt_lin_prime
-- @category leansmt-tests-arith
-- @note lean-smt Test/Int/linarith.lean (smt [h1, h2, h3, h4])
(prime : Int → Prop) (w x y z : Int) (h1 : 4*x + (-3)*y + 6*w ≤ 0) (h2 : (-1)*x < 0) (h3 : y < 0) (h4 : w ≥ 0)
    (h5 : prime x) : False
-- @end

-- @problem lsmt_lin_nl_products
-- @category leansmt-tests-nonlinear
-- @note lean-smt Test/Int/linarith.lean (81 product hypotheses; smt [a, a_1, ..., a_8])
(u v x y A B : Int)
(a : 0 < A)
(a_1 : 0 <= 1 - A)
(a_2 : 0 <= B - 1)
(a_3 : 0 <= B - x)
(a_4 : 0 <= B - y)
(a_5 : 0 <= u)
(a_6 : 0 <= v)
(a_7 : 0 < A - u)
(a_8 : 0 < A - v) :
 (0 < A * A)
-> (0 <= A * (1 - A))
-> (0 <= A * (B - 1))
-> (0 <= A * (B - x))
-> (0 <= A * (B - y))
-> (0 <= A * u)
-> (0 <= A * v)
-> (0 < A * (A - u))
-> (0 < A * (A - v))
-> (0 <= (1 - A) * A)
-> (0 <= (1 - A) * (1 - A))
-> (0 <= (1 - A) * (B - 1))
-> (0 <= (1 - A) * (B - x))
-> (0 <= (1 - A) * (B - y))
-> (0 <= (1 - A) * u)
-> (0 <= (1 - A) * v)
-> (0 <= (1 - A) * (A - u))
-> (0 <= (1 - A) * (A - v))
-> (0 <= (B - 1) * A)
-> (0 <= (B - 1) * (1 - A))
-> (0 <= (B - 1) * (B - 1))
-> (0 <= (B - 1) * (B - x))
-> (0 <= (B - 1) * (B - y))
-> (0 <= (B - 1) * u)
-> (0 <= (B - 1) * v)
-> (0 <= (B - 1) * (A - u))
-> (0 <= (B - 1) * (A - v))
-> (0 <= (B - x) * A)
-> (0 <= (B - x) * (1 - A))
-> (0 <= (B - x) * (B - 1))
-> (0 <= (B - x) * (B - x))
-> (0 <= (B - x) * (B - y))
-> (0 <= (B - x) * u)
-> (0 <= (B - x) * v)
-> (0 <= (B - x) * (A - u))
-> (0 <= (B - x) * (A - v))
-> (0 <= (B - y) * A)
-> (0 <= (B - y) * (1 - A))
-> (0 <= (B - y) * (B - 1))
-> (0 <= (B - y) * (B - x))
-> (0 <= (B - y) * (B - y))
-> (0 <= (B - y) * u)
-> (0 <= (B - y) * v)
-> (0 <= (B - y) * (A - u))
-> (0 <= (B - y) * (A - v))
-> (0 <= u * A)
-> (0 <= u * (1 - A))
-> (0 <= u * (B - 1))
-> (0 <= u * (B - x))
-> (0 <= u * (B - y))
-> (0 <= u * u)
-> (0 <= u * v)
-> (0 <= u * (A - u))
-> (0 <= u * (A - v))
-> (0 <= v * A)
-> (0 <= v * (1 - A))
-> (0 <= v * (B - 1))
-> (0 <= v * (B - x))
-> (0 <= v * (B - y))
-> (0 <= v * u)
-> (0 <= v * v)
-> (0 <= v * (A - u))
-> (0 <= v * (A - v))
-> (0 < (A - u) * A)
-> (0 <= (A - u) * (1 - A))
-> (0 <= (A - u) * (B - 1))
-> (0 <= (A - u) * (B - x))
-> (0 <= (A - u) * (B - y))
-> (0 <= (A - u) * u)
-> (0 <= (A - u) * v)
-> (0 < (A - u) * (A - u))
-> (0 < (A - u) * (A - v))
-> (0 < (A - v) * A)
-> (0 <= (A - v) * (1 - A))
-> (0 <= (A - v) * (B - 1))
-> (0 <= (A - v) * (B - x))
-> (0 <= (A - v) * (B - y))
-> (0 <= (A - v) * u)
-> (0 <= (A - v) * v)
-> (0 < (A - v) * (A - u))
-> (0 < (A - v) * (A - v))
->
 u * y + v * x + u * v < 3 * A * B
-- @end

-- @problem lsmt_lin_fm_neg_goal
-- @category leansmt-tests-arith
-- @note lean-smt Test/linarith.lean (Int instance; smt [h1, h2, h3])
(x y z : Int) (h1 : 2*x < 3*y) (h2 : -4*x + 2*z < 0) (h3 : x*y < 5) : ¬ 12*y - 4* z < 0
-- @end

-- ===================================================================== lean-smt Test/Unit/Int.lean

-- @problem lsmt_unit_int_lit
-- @category leansmt-tests-arith
-- @note lean-smt Test/Unit/Int.lean
: (1 : Int) < 2
-- @end

-- @problem lsmt_unit_int_eq_lt
-- @category leansmt-tests-arith
-- @note lean-smt Test/Unit/Int.lean
{x : Int} : x = 1 → x < 2
-- @end

-- @problem lsmt_unit_int_sq_nonneg
-- @category leansmt-tests-nonlinear
-- @note lean-smt Test/Unit/Int.lean
{x : Int} : x * x ≥ 0
-- @end

-- @problem lsmt_unit_int_eq_mul_nonneg
-- @category leansmt-tests-nonlinear
-- @note lean-smt Test/Unit/Int.lean
{x y : Int} : x = y → x * y ≥ 0
-- @end

-- ===================================================================== lean-smt Test/EUF, Quant, Unit/Quant, Examples

-- @problem lsmt_euf_example
-- @category leansmt-tests-euf
-- @note lean-smt Test/EUF/Example.lean
[Nonempty U] {f : U → U → U} {a b c d : U} : (a = b) → (c = d) → p1 ∧ True → (¬ p1) ∨ (p2 ∧ p3) → (¬ p3) ∨ (¬ (f a c = f b d)) → False
-- @end

-- @problem lsmt_euf_example_hyps
-- @category leansmt-tests-euf
-- @note lean-smt Test/EUF/Example.lean (smt [*])
[Nonempty U] {f : U → U → U} {a b c d : U}
  (h0 : a = b) (h1 : c = d) (h2 : p1 ∧ True) (h3 : (¬ p1) ∨ (p2 ∧ p3)) (h4 : (¬ p3) ∨ (¬ (f a c = f b d))) : False
-- @end

-- @problem lsmt_euf_issue100
-- @category leansmt-tests-quant
-- @note lean-smt Test/EUF/Issue100.lean (hnext after `simp only [funextEq]`; smt [hnext])
{node round value : Type}
  (rel : node → round → round → value → Prop)
  (upd_rel : node → round → round → value → Prop)
  (hnext : ∀ (x : node) (x_1 x_2 : round) (x_3 : value), upd_rel x x_1 x_2 x_3 = rel x x_1 x_2 x_3)
  : True
-- @end

-- @problem lsmt_euf_issue126
-- @category leansmt-tests-quant
-- @note lean-smt Test/EUF/Issue126.lean (smt [nsih, noh, nsg, nne, ha, hb])
(n a r v : Type)
  [Nonempty n] [Nonempty a] [Nonempty r] [Nonempty v]
  (b : a → Prop)
  (nmm : a → n → Prop) (ne ngt nm : n → Prop)
  (nsih : ∀ (s1 s2 : n), ∃ a, nmm a s1 ∧ nmm a s2 ∧ ¬b a)
  (noh : ∀ (s : n), ngt s → ∃ a, nmm a s ∧ ¬b a)
  (nsg : ∀ (s : n), nm s → ngt s)
  (nne : ∀ (s : n), ngt s → ¬ne s)
  (sa : a → a → r → v → Prop)
  (sb sc : a → a → a → r → v → Prop) (sg : a → r → Prop)
  (sd se sf : a → a → r → v → Prop)
  (ha :
    (∀ (s d₁ d₂ : a) (r : r) (v₁ v₂ : v),
        ¬b d₁ ∧ ¬b d₂ ∧ sf d₁ s r v₁ ∧ sf d₂ s r v₂ → v₁ = v₂) ∧
      (∀ (s d : a) (r : r) (v : v),
          ¬b s ∧ ¬b d ∧ sf d s r v →
            sg s r ∧ ∀ (d : a), sa s d r v) ∧
        (∀ (s d : a) (r : r) (v : v),
            ¬b s ∧ ¬b d ∧ se d s r v →
              sg s r ∧ ∀ (d : a), sa s d r v) ∧
          (∀ (s o d₁ d₂ : a) (r : r) (v₁ v₂ : v),
              ¬b s → sc s d₁ o r v₁ ∧ sc s d₂ o r v₂ → v₁ = v₂) ∧
            (∀ (s o d₁ d₂ : a) (r : r) (v₁ v₂ : v),
                ¬b s → sb s d₁ o r v₁ ∧ sb s d₂ o r v₂ → v₁ = v₂) ∧
              (∀ (s d₁ d₂ : a) (r : r) (v₁ v₂ : v),
                  ¬b s → sa s d₁ r v₁ ∧ sa s d₂ r v₂ → v₁ = v₂) ∧
                (∀ (s d : a) (r : r) (v : v),
                    ¬b s → ((∀ (d : a), sa s d r v) ↔ sa s d r v)) ∧
                  (∀ (n o : a) (r : r) (v : v),
                      ¬b n →
                        sf n o r v →
                          ∃ q,
                            nm q ∧
                              ∀ (s : a), nmm s q → sc s n o r v) ∧
                    (∀ (n o : a) (r : r) (v : v),
                        ¬b n →
                          se n o r v →
                            (∃ q,
                                nm q ∧
                                  ∀ (s : a), nmm s q → sb s n o r v) ∨
                              ∃ q,
                                ngt q ∧
                                  ∀ (s : a), nmm s q → sc s n o r v) ∧
                      (∀ (n d o : a) (r : r) (v : v),
                          ¬b n → (se n o r v ↔ sc n d o r v)) ∧
                        (∀ (n o : a) (r : r) (v : v),
                            ¬b n → sd n o r v → sa o n r v) ∧
                          (∀ (n d o : a) (r : r) (v : v),
                              ¬b n → (sd n o r v ↔ sb n d o r v)) ∧
                            ∀ (s : a) (r : r),
                              ¬b s → (sg s r ↔ ∃ v, ∀ (d : a), sa s d r v))
  (ta : a → a → r → v → Prop)
  (tb tc : a → a → a → r → v → Prop) (tg : a → r → Prop)
  (td te tf : a → a → r → v → Prop)
  (hb :
    (∀ (s d : a) (r : r) (v : v),
        ¬b s ∧ (sa s d r v ↔ ta s d r v) ∨
          b s ∧ (sa s d r v → ta s d r v)) ∧
      (∀ (s d o : a) (r : r) (v : v),
          ¬b s ∧ (sb s d o r v ↔ tb s d o r v) ∨
            b s ∧ (sb s d o r v → tb s d o r v)) ∧
        (∀ (s d o : a) (r : r) (v : v),
            ¬b s ∧ (sc s d o r v ↔ tc s d o r v) ∨
              b s ∧ (sc s d o r v → tc s d o r v)) ∧
          (∀ (a_2 : a) (a_3 : r), sg a_2 a_3 = tg a_2 a_3) ∧
            (∀ (a_2 a_3 : a) (a_4 : r) (a_5 : v),
                sd a_2 a_3 a_4 a_5 = td a_2 a_3 a_4 a_5) ∧
              (∀ (a_2 a_3 : a) (a_4 : r) (a_5 : v),
                  se a_2 a_3 a_4 a_5 = te a_2 a_3 a_4 a_5) ∧
                ∀ (a_2 a_3 : a) (a_4 : r) (a_5 : v),
                  sf a_2 a_3 a_4 a_5 = tf a_2 a_3 a_4 a_5)
  (n o : a) (r : r) (v : v) :
  ¬b n →
    te n o r v →
      (∃ q, nm q ∧ ∀ (s : a), nmm s q → tb s n o r v) ∨
        ∃ q,
          ngt q ∧ ∀ (s : a), nmm s q → tc s n o r v
-- @end

-- @problem lsmt_euf_issue97
-- @category leansmt-tests-quant
-- @note lean-smt Test/EUF/Issue97.lean (smt [hnext])
{round : Type} [round_dec : DecidableEq round]
  (st_one_a : round → Prop) (st'_one_a : round → Prop)
  (hnext : ∃ r, (∀ (x : round), st'_one_a x = if x = r then True else st_one_a x))
  : True
-- @end

-- @problem lsmt_demo_inverse
-- @category leansmt-tests-quant
-- @uses lsmtpre_demo
-- @lemmas lsmt_assoc op, lsmt_inverse op inv e, lsmt_ident op e
-- @note lean-smt Test/Examples/Demo.lean inverse' (group axioms as preamble axioms; term hints)
{G : Type} (op : G → G → G) (inv : G → G) (e : G) : ∀ a, op a (inv a) = e
-- @end

-- @problem lsmt_demo_identity
-- @category leansmt-tests-quant
-- @uses lsmtpre_demo
-- @lemmas lsmt_assoc op, lsmt_inverse op inv e, lsmt_ident op e, lsmt_inverse' op inv e
-- @note lean-smt Test/Examples/Demo.lean identity'
{G : Type} (op : G → G → G) (inv : G → G) (e : G) : ∀ a, op a e = a
-- @end

-- @problem lsmt_demo_unique_identity
-- @category leansmt-tests-quant
-- @uses lsmtpre_demo
-- @lemmas lsmt_assoc op, lsmt_inverse op inv e, lsmt_ident op e
-- @note lean-smt Test/Examples/Demo.lean unique_identity
{G : Type} (op : G → G → G) (inv : G → G) (e : G) : ∀ e', (∀ z, op e' z = z) → e' = e
-- @end

-- @problem lsmt_quant_split3
-- @category leansmt-tests-quant
-- @note lean-smt Test/Quant.lean
{U : Type} [Nonempty U] {p : U → Prop} :
  (∀ x y z, p x ∧ p y ∧ p z) = ((∀ x, p x) ∧ (∀ y, p y) ∧ (∀ z, p z))
-- @end

-- @problem lsmt_uquant_1
-- @category leansmt-tests-quant
-- @note lean-smt Test/Unit/Quant.lean
{p q r : U → Prop} : (∀ x, p x ∧ q x ∧ r x) = ((∀ x, p x) ∧ (∀ x, q x) ∧ (∀ x, r x))
-- @end

-- @problem lsmt_uquant_2
-- @category leansmt-tests-quant
-- @note lean-smt Test/Unit/Quant.lean
{p q : U → U → Prop} : (∀ x y, p x y ∧ q x y) = ((∀ x y, p x y) ∧ (∀ x y, q x y))
-- @end

-- @problem lsmt_uquant_3
-- @category leansmt-tests-quant
-- @note lean-smt Test/Unit/Quant.lean
{p : U → Prop} {q : Prop} : (∀ x, p x ∨ q) = ((∀ x, p x) ∨ q)
-- @end

-- @problem lsmt_uquant_4
-- @category leansmt-tests-quant
-- @note lean-smt Test/Unit/Quant.lean
{p q : U → Prop} : (∀ x, (∀ y, p y) ∨ q x) = ((∀ y, p y) ∨ (∀ x, q x))
-- @end

-- @problem lsmt_uquant_5
-- @category leansmt-tests-quant
-- @note lean-smt Test/Unit/Quant.lean
{p : Prop} {q : U → Prop} : (∀ x, p ∨ q x) = (p ∨ (∀ x, q x))
-- @end

-- @problem lsmt_uquant_6
-- @category leansmt-tests-quant
-- @note lean-smt Test/Unit/Quant.lean
{p q r : U → Prop} : (∀ x y z, p x ∨ q y ∨ r z) = ((∀ x, p x) ∨ (∀ y, q y) ∨ (∀ z, r z))
-- @end

-- @problem lsmt_uquant_7
-- @category leansmt-tests-quant
-- @note lean-smt Test/Unit/Quant.lean
{p : U → Prop} {q : U → U → Prop} {r : Prop} : (∀ x y₁ y₂, p x ∨ q y₁ y₂ ∨ r) = ((∀ x, p x) ∨ (∀ y₁ y₂, q y₁ y₂) ∨ r)
-- @end

-- @problem lsmt_uquant_8
-- @category leansmt-tests-quant
-- @note lean-smt Test/Unit/Quant.lean
[Decidable c] {p q : U → Prop} : (∀ x, ite c (p x) (q x)) = ite c (∀ x, p x) (∀ x, q x)
-- @end

-- @problem lsmt_uquant_9
-- @category leansmt-tests-quant
-- @note lean-smt Test/Unit/Quant.lean
[Decidable c] {p q : U → U → Prop} : (∀ x y, ite c (p x y) (q x y)) = ite c (∀ x y, p x y) (∀ x y, q x y)
-- @end

-- @problem lsmt_uquant_10
-- @category leansmt-tests-quant
-- @note lean-smt Test/Unit/Quant.lean
{p : U → U → U → Prop} : (∀ x y z, p x y z) = (∀ y z x, p x y z)
-- @end

-- @problem lsmt_uquant_11
-- @category leansmt-tests-quant
-- @note lean-smt Test/Unit/Quant.lean
{t : U} {p : U → Prop} : (∀ y, y ≠ t ∨ p y) = p t
-- @end

-- @problem lsmt_uquant_12
-- @category leansmt-tests-quant
-- @note lean-smt Test/Unit/Quant.lean
{t : U} : (∀ x, x ≠ t) = False
-- @end

-- @problem lsmt_unit_intros
-- @category leansmt-tests-euf
-- @note lean-smt Test/Unit/Intros.lean
: ∀ {U : Type → Type} [∀ T, Nonempty (U T)] {T : Type} [Nonempty T] (f : U T → T) (x : U T),
  f x = f x
-- @end

-- ===================================================================== lean-smt Test/Unit/Datatype.lean

-- @problem lsmt_dt_color
-- @category leansmt-tests-datatype
-- @uses lsmtpre_color
-- @note lean-smt Test/Unit/Datatype.lean (Color renamed LsmtColor)
: LsmtColor.red ≠ LsmtColor.blue
-- @end

-- @problem lsmt_dt_mynat_zero_succ
-- @category leansmt-tests-datatype
-- @uses lsmtpre_mynat
-- @note lean-smt Test/Unit/Datatype.lean
: .zero ≠ mynat.succ .zero
-- @end

-- @problem lsmt_dt_mynat2_zero_succ
-- @category leansmt-tests-datatype
-- @uses lsmtpre_mynat
-- @note lean-smt Test/Unit/Datatype.lean
: .zero ≠ mynat'.succ .zero .zero
-- @end

-- @problem lsmt_dt_sum_zero
-- @category leansmt-tests-datatype
-- @uses lsmtpre_mynat
-- @note lean-smt Test/Unit/Datatype.lean (zero case of the induction, smt [*])
(add : mynat → mynat → mynat) (sum : mynat → mynat) (div2 : mynat → mynat) (mul : mynat → mynat → mynat)
  (hadd : ∀ m, add m .zero = m) (hadd' : ∀ m n, add m (.succ n) = .succ (add m n))
  (hmul : ∀ m, mul m .zero = .zero) (hmul' : ∀ m n, mul m (.succ n) = add (mul m n) m)
  (hmuladd : ∀ m n k, mul m (add n k) = add (mul m n) (mul m k))
  (hmulcomm : ∀ m n, mul m n = mul n m)
  (h : sum .zero = .zero) (h1 : ∀ n, sum (mynat.succ n) = add (sum n) (.succ n)) :
  mul (.succ (.succ .zero)) (sum .zero) = mul (.succ .zero) .zero
-- @end

-- @problem lsmt_dt_sum_succ
-- @category leansmt-tests-datatype
-- @uses lsmtpre_mynat
-- @note lean-smt Test/Unit/Datatype.lean (succ case of the induction, smt [*])
(add : mynat → mynat → mynat) (sum : mynat → mynat) (div2 : mynat → mynat) (mul : mynat → mynat → mynat)
  (hadd : ∀ m, add m .zero = m) (hadd' : ∀ m n, add m (.succ n) = .succ (add m n))
  (hmul : ∀ m, mul m .zero = .zero) (hmul' : ∀ m n, mul m (.succ n) = add (mul m n) m)
  (hmuladd : ∀ m n k, mul m (add n k) = add (mul m n) (mul m k))
  (hmulcomm : ∀ m n, mul m n = mul n m)
  (h : sum .zero = .zero) (h1 : ∀ n, sum (mynat.succ n) = add (sum n) (.succ n)) (n : mynat)
  (ih : mul (.succ (.succ .zero)) (sum n) = mul (.succ n) n) :
  mul (.succ (.succ .zero)) (sum (.succ n)) = mul (.succ (.succ n)) (.succ n)
-- @end

-- @problem lsmt_dt_add_assoc_zero
-- @category leansmt-tests-datatype
-- @uses lsmtpre_mynat
-- @lemmas mynat.add
-- @note lean-smt Test/Unit/Datatype.lean mynat.add_assoc zero case (smt [mynat.add, *])
(m n : mynat) : mynat.add m (mynat.add n .zero) = mynat.add (mynat.add m n) .zero
-- @end

-- @problem lsmt_dt_add_assoc_succ
-- @category leansmt-tests-datatype
-- @uses lsmtpre_mynat
-- @lemmas mynat.add
-- @note lean-smt Test/Unit/Datatype.lean mynat.add_assoc succ case (smt [mynat.add, *])
(m n k : mynat) (ih : mynat.add m (mynat.add n k) = mynat.add (mynat.add m n) k) :
  mynat.add m (mynat.add n (.succ k)) = mynat.add (mynat.add m n) (.succ k)
-- @end

-- ===================================================================== lean-smt Test/Issues, Auto

-- @problem lsmt_issue215a
-- @category leansmt-tests-quant
-- @note lean-smt Test/Issues/Issue215a.lean (all hint names are local hyps)
(st_p_bit st_c_bit : Bool) (st_p2c_bit : Nat → Bool)
  (st_p2c_head st_p2c_tail : Nat) (st_c2p_bit : Nat → Bool) (st_c2p_head st_c2p_tail st_first_new : Nat)
  (hinv_left : st_p_bit = st_c_bit → st_first_new ≤ st_c2p_tail)
  (hinv_right_left : (st_p_bit != st_c_bit) = true → st_first_new ≤ st_p2c_tail)
  (hinv_right_right_left :
    ∀ (N : Nat), st_p_bit = st_c_bit → st_p2c_head ≤ N → N < st_p2c_tail → N ≥ 0 → st_p2c_bit N = st_p_bit)
  (hinv_right_right_right_left :
    ∀ (N : Nat),
      st_p_bit = st_c_bit →
        st_c2p_head ≤ N → N < st_c2p_tail → N < st_first_new → N ≥ 0 → (st_c2p_bit N != st_p_bit) = true)
  (hinv_right_right_right_right_left :
    ∀ (N : Nat),
      st_p_bit = st_c_bit → st_c2p_head ≤ N → N < st_c2p_tail → st_first_new ≤ N → N ≥ 0 → st_c2p_bit N = st_p_bit)
  (hinv_right_right_right_right_right_left :
    ∀ (N : Nat),
      (st_p_bit != st_c_bit) = true → st_c2p_head ≤ N → N < st_c2p_tail → N ≥ 0 → (st_c2p_bit N != st_p_bit) = true)
  (hinv_right_right_right_right_right_right_left :
    ∀ (N : Nat),
      (st_p_bit != st_c_bit) = true →
        st_p2c_head ≤ N → N < st_p2c_tail → N < st_first_new → N ≥ 0 → (st_p2c_bit N != st_p_bit) = true)
  (hinv_right_right_right_right_right_right_right :
    ∀ (N : Nat),
      (st_p_bit != st_c_bit) = true →
        st_p2c_head ≤ N → N < st_p2c_tail → st_first_new ≤ N → N ≥ 0 → st_p2c_bit N = st_p_bit)
  (a : st_p2c_head < st_p2c_tail) (N : Nat) (a_1 : st_p_bit = st_c_bit) (a_2 : st_p2c_head + 1 ≤ N)
  (a_3 : N < st_p2c_tail) (a_4 : N ≥ 0) : st_p2c_bit N = st_p_bit
-- @end

-- @problem lsmt_issue215b
-- @category leansmt-tests-quant
-- @note lean-smt Test/Issues/Issue215b.lean (all hint names are local hyps)
{has : True} {st_p_bit : Bool} {st_c_bit : Bool} {st_p2c_bit : Nat →
  Bool} {st_p2c_head : Nat} {st_p2c_tail : Nat} {st_c2p_bit : Nat →
  Bool} {st_c2p_head : Nat} {st_c2p_tail : Nat} {st_first_new : Nat} {hinv_left : st_p_bit = st_c_bit →
  st_first_new ≤
    st_c2p_tail} {hinv_right_left : (st_p_bit != st_c_bit) = true →
  st_first_new ≤
    st_p2c_tail} {hinv_right_right_left : ∀ (N : Nat),
  st_p_bit = st_c_bit →
    st_p2c_head ≤ N →
      N < st_p2c_tail →
        N ≥ 0 →
          st_p2c_bit N =
            st_p_bit} {hinv_right_right_right_left : ∀ (N : Nat),
  st_p_bit = st_c_bit →
    st_c2p_head ≤ N →
      N < st_c2p_tail →
        N < st_first_new →
          N ≥ 0 →
            (st_c2p_bit N != st_p_bit) =
              true} {hinv_right_right_right_right_left : ∀ (N : Nat),
  st_p_bit = st_c_bit →
    st_c2p_head ≤ N →
      N < st_c2p_tail →
        st_first_new ≤ N →
          N ≥ 0 →
            st_c2p_bit N =
              st_p_bit} {hinv_right_right_right_right_right_left : ∀ (N : Nat),
  (st_p_bit != st_c_bit) = true →
    st_c2p_head ≤ N →
      N < st_c2p_tail →
        N ≥ 0 →
          (st_c2p_bit N != st_p_bit) =
            true} {hinv_right_right_right_right_right_right_left : ∀ (N : Nat),
  (st_p_bit != st_c_bit) = true →
    st_p2c_head ≤ N →
      N < st_p2c_tail →
        N < st_first_new →
          N ≥ 0 →
            (st_p2c_bit N != st_p_bit) =
              true} {hinv_right_right_right_right_right_right_right : ∀ (N : Nat),
  (st_p_bit != st_c_bit) = true →
    st_p2c_head ≤ N →
      N < st_p2c_tail →
        st_first_new ≤ N →
          N ≥ 0 →
            st_p2c_bit N =
              st_p_bit} {a : st_c2p_head <
  st_c2p_tail} : if st_c2p_bit st_c2p_head = st_p_bit then (!st_p_bit) = st_c_bit → st_p2c_tail ≤ st_c2p_tail
else st_p_bit = st_c_bit → st_first_new ≤ st_c2p_tail
-- @end

-- @problem lsmt_issue215c
-- @category leansmt-tests-quant
-- @note lean-smt Test/Issues/Issue215c.lean (all hint names are local hyps)
{has : True} {st_p_bit : Bool} {st_c_bit : Bool} {st_p2c_bit : Nat →
  Bool} {st_p2c_head : Nat} {st_p2c_tail : Nat} {st_c2p_bit : Nat →
  Bool} {st_c2p_head : Nat} {st_c2p_tail : Nat} {st_first_new : Nat} {hinv_left : st_p_bit = st_c_bit →
  st_first_new ≤
    st_c2p_tail} {hinv_right_left : (st_p_bit != st_c_bit) = true →
  st_first_new ≤
    st_p2c_tail} {hinv_right_right_left : ∀ (N : Nat),
  st_p_bit = st_c_bit →
    st_p2c_head ≤ N →
      N < st_p2c_tail →
        N ≥ 0 →
          st_p2c_bit N =
            st_p_bit} {hinv_right_right_right_left : ∀ (N : Nat),
  st_p_bit = st_c_bit →
    st_c2p_head ≤ N →
      N < st_c2p_tail →
        N < st_first_new →
          N ≥ 0 →
            (st_c2p_bit N != st_p_bit) =
              true} {hinv_right_right_right_right_left : ∀ (N : Nat),
  st_p_bit = st_c_bit →
    st_c2p_head ≤ N →
      N < st_c2p_tail →
        st_first_new ≤ N →
          N ≥ 0 →
            st_c2p_bit N =
              st_p_bit} {hinv_right_right_right_right_right_left : ∀ (N : Nat),
  (st_p_bit != st_c_bit) = true →
    st_c2p_head ≤ N →
      N < st_c2p_tail →
        N ≥ 0 →
          (st_c2p_bit N != st_p_bit) =
            true} {hinv_right_right_right_right_right_right_left : ∀ (N : Nat),
  (st_p_bit != st_c_bit) = true →
    st_p2c_head ≤ N →
      N < st_p2c_tail →
        N < st_first_new →
          N ≥ 0 →
            (st_p2c_bit N != st_p_bit) =
              true} {hinv_right_right_right_right_right_right_right : ∀ (N : Nat),
  (st_p_bit != st_c_bit) = true →
    st_p2c_head ≤ N →
      N < st_p2c_tail →
        st_first_new ≤ N →
          N ≥ 0 →
            st_p2c_bit N =
              st_p_bit} {a : st_c2p_head <
  st_c2p_tail} : if st_c2p_bit st_c2p_head = st_p_bit then ((!st_p_bit) != st_c_bit) = true → st_p2c_tail ≤ st_p2c_tail
else (st_p_bit != st_c_bit) = true → st_first_new ≤ st_p2c_tail
-- @end

-- @problem lsmt_reconstruct_arith_sum_ub
-- @category leansmt-tests-arith
-- @note lean-smt Test/Issues/ReconstructArithSumUB.lean (smt +mono; auto-bound implicits)
{var_3i : Int} : (var_3i = var_3i' ∧
        var_2i = var_2i' ∧ (¬var_4i ≤ 0 ∧ var_4i + (-1 * var_5i + -1 * var_4i') = 0) ∧ var_5i + -1 * var_5i' = -1) ∧
      var_1i' = true ∧ var_1i = true ∧ var_0i' = 1 ∧ var_0i = 1 ∨
    (var_5i = var_5i' ∧ var_4i = var_4i' ∧ var_3i = var_3i' ∧ var_3i = var_2i' ∧ var_4i ≤ 0) ∧
        var_1i' = true ∧ var_1i = true ∧ var_0i' = 2 ∧ var_0i = 1 ∨
      ((((¬1 ≤ var_5i ∧ var_3i = var_2i') ∧ var_3i = var_3i') ∧ var_4i = var_4i') ∧ var_5i = var_5i') ∧
          var_1i' = true ∧ var_1i = true ∧ var_0i = 3 ∧ var_0i' = 2 ∨
        (var_5i = var_5i' ∧ var_4i = var_4i' ∧ var_3i = var_3i' ∧ 1 ≤ var_5i ∧ var_2i = var_2i') ∧
          var_1i' = true ∧ var_1i = true ∧ var_0i = 3 ∧ var_0i' = 1 →
  ¬(¬0 ≤ var_4i ∨ ¬0 ≤ var_4i ∧ ¬var_0i = 3) →
    ¬(¬0 ≤ var_4i' ∨ ¬0 ≤ var_4i' ∧ ¬var_0i' = 3) → ¬var_0i = 3 ∧ ¬var_5i ≤ 2 → ¬var_0i' = 3 ∧ ¬var_5i' ≤ 2
-- @end

-- @problem lsmt_auto_head
-- @category leansmt-tests-datatype
-- @note lean-smt Test/Auto.lean (no Mathlib needed; local `have h₂` turned into a hypothesis)
(x : α) (h₂ : ∀ (x : α) (ys : List α), List.head? (x :: ys) = .some x) : List.head? [x] = .some x
-- @end

-- @problem lsmt_auto_append
-- @category leansmt-tests-datatype
-- @note lean-smt Test/Auto.lean (no Mathlib needed; local `have h` turned into a hypothesis; smt +mono [h])
(x y : α) (h : ∀ (x y : List α), x ++ y = x.append y) : [x] ++ [y] = [x, y]
-- @end

-- ===================================================================== grind tests (Lean v4.37.0-rc1 tests/elab)

-- @problem gt_10885_L1
-- @category grind-tests-arith
-- @note grind tests v4.37.0-rc1 tests/elab/grind_10885.lean:1
{a b : Nat} (ha : 1 ≤ a) : (a - 1 + 1) * b = a * b
-- @end

-- @problem gt_11124_L13
-- @category grind-tests-list
-- @note grind tests v4.37.0-rc1 tests/elab/grind_11124.lean:13
(a b : List Nat)
    : a = [] → b = [1] → a = b ∨ p → p
-- @end

-- @preamble gtpre_11259_L9
inductive Lst (α : Type u) where
  | nil : Lst α
  | cons (head : α) (tail : Lst α) : Lst α


structure Prd (α : Type u) (β : Type v) where
  fst : α
  snd : β
-- @end

-- @problem gt_11259_L9
-- @category grind-tests-defs
-- @uses gtpre_11259_L9
-- @note grind tests v4.37.0-rc1 tests/elab/grind_11259.lean:9
: sizeOf (@Lst.nil Nat) < sizeOf (Lst.cons 10 .nil)
-- @end

-- @preamble gtpre_11449_L3
opaque double : Nat → Nat

def P (n : Nat) : Prop := n >= 0
-- @end

-- @problem gt_11449_L3
-- @category grind-tests-defs
-- @uses gtpre_11449_L3
-- @lemmas P
-- @note grind tests v4.37.0-rc1 tests/elab/grind_11449.lean:3
(n : Nat) : P n
-- @end

-- @problem gt_11515_L43
-- @category grind-tests-arith
-- @note grind tests v4.37.0-rc1 tests/elab/grind_11515.lean:43
(m n : Nat) (h : 4 ∣ m) : 4 ∣ m * n
-- @end

-- @problem gt_11539_2_L1
-- @category grind-tests-euf
-- @note grind tests v4.37.0-rc1 tests/elab/grind_11539_2.lean:1
(a b : Nat) (f g : Nat → Nat)
    (hf : (∀ i ≤ a, f i ≤ f (i + 1)) ∧ f 0 = 0)
    (hg : (∀ i ≤ b, g i ≤ g (i + 1)) ∧ g 0 = 0 ∧ g b = 0) :
    g (a + b - a) = 0
-- @end

-- @problem gt_11622_L1
-- @category grind-tests-arith
-- @note grind tests v4.37.0-rc1 tests/elab/grind_11622.lean:1
{x y : Int} : y = 0 → (x.fdiv y) = 0
-- @end

-- @problem gt_11622_L7
-- @category grind-tests-arith
-- @note grind tests v4.37.0-rc1 tests/elab/grind_11622.lean:7
{x y : Int} : x.sign = 0 → x*y = 0
-- @end

-- @preamble gtpre_11633_L5
inductive MyBool where
| i0
| other
-- @end

-- @problem gt_11633_L5
-- @category grind-tests-defs
-- @uses gtpre_11633_L5
-- @note grind tests v4.37.0-rc1 tests/elab/grind_11633.lean:5
(b: MyBool)
       (h: b = .i0)
: match b with | .i0 => True | _ => False
-- @end

-- @preamble gtpre_12390_L12
variable {α β : Type}


axiom foo (f : α → β) : β


axiom fooProp : β → Prop


axiom fooProp_foo {f : α → β} : fooProp (foo (fun x ↦ f x))

axiom fooProp_foo' {f : α → β} : fooProp (foo f)


attribute [grind ←] fooProp_foo -- should work
-- @end

-- @problem gt_12390_L12
-- @category grind-tests-defs
-- @uses gtpre_12390_L12
-- @lemmas fooProp_foo
-- @note grind tests v4.37.0-rc1 tests/elab/grind_12390.lean:12
{f : α → β} : fooProp (foo f)
-- @end

-- @problem gt_12581_L5
-- @category grind-tests-euf
-- @note grind tests v4.37.0-rc1 tests/elab/grind_12581.lean:5
{a b c d : Int} (f : Int → Nat → Int) (h₁ : a = 0) (h₁' : ∀ k, 0 ≤ f c k) (h₂ : b = 0) (h₂' : ∀ k, 0 ≤ f d k) :
    a + b = 0 ∧ ∀ k, 0 ≤ f c k + f d k
-- @end

-- @problem gt_12812_L5
-- @category grind-tests-list
-- @note grind tests v4.37.0-rc1 tests/elab/grind_12812.lean:5
(xs : List Int) (h : xs[0]? = some (-1)) : xs[0]? = some (-1)
-- @end

-- @problem gt_15541_L13
-- @category grind-tests-euf
-- @note grind tests v4.37.0-rc1 tests/elab/grind_15541.lean:13
(f : Nat → Nat) (hf : ∀ x, f x = x) (n : Nat) (h : n ≤ 4) :
    n ≤ f (OfNat.ofNat 4 : Nat)
-- @end

-- @problem gt_15621_L11
-- @category grind-tests-arith
-- @note grind tests v4.37.0-rc1 tests/elab/grind_15621.lean:11
(n m : Nat) : ((n - m : Nat) : Int) ≤ n
-- @end

-- @preamble gtpre_15700_L18
def headPos (xs : List Nat) (h : ∀ i, i < xs.length → 0 < xs[i]!) : Nat :=
  match xs with
  | a :: _ => a
  | [] => 1
-- @end

-- @problem gt_15700_L18
-- @category grind-tests-list
-- @uses gtpre_15700_L18
-- @lemmas headPos
-- @note grind tests v4.37.0-rc1 tests/elab/grind_15700.lean:18
(xs : List Nat) (h : ∀ i, i < xs.length → 0 < xs[i]!) (hx : xs = [3]) :
    headPos xs h = 3
-- @end

-- @problem gt_15721_L6
-- @category grind-tests-euf
-- @note grind tests v4.37.0-rc1 tests/elab/grind_15721.lean:6
(q r : Prop) (h₁ : (fun _ : Nat => True) = fun _ => q)
    (h₂ : (fun _ : Nat => False) = fun _ => r) (h₃ : (fun _ : Nat => q) = fun _ => r) : False
-- @end

-- @preamble gtpre_15726_L22
structure Foo where
  x : Nat


instance : HAdd Nat Foo Foo := ⟨fun a f => ⟨a + f.x⟩⟩

instance : HSub Nat Foo Foo := ⟨fun a f => ⟨a - f.x⟩⟩

instance : HPow Nat Nat Foo := ⟨fun a _ => ⟨a⟩⟩
-- @end

-- @problem gt_15726_L22
-- @category grind-tests-defs
-- @uses gtpre_15726_L22
-- @note grind tests v4.37.0-rc1 tests/elab/grind_15726.lean:22
(c : Nat) (a b : Foo) (h : c + a = b) : c + a = b
-- @end

-- @problem gt_15871_L11
-- @category grind-tests-euf
-- @note grind tests v4.37.0-rc1 tests/elab/grind_15871.lean:11
(p q : Bool) : (p && p && q) = (p && q)
-- @end

-- @preamble gtpre_16024_L18
def f (n : Nat) : Nat := n + 1


axiom f_injective_xax : Function.Injective f
@[grind inj]
theorem f_injective : Function.Injective f := by
  first | exact f_injective_xax  | exact f_injective_xax | (apply f_injective_xax <;> assumption)
-- @end

-- @problem gt_16024_L18
-- @category grind-tests-defs
-- @uses gtpre_16024_L18
-- @lemmas f_injective
-- @note grind tests v4.37.0-rc1 tests/elab/grind_16024.lean:18 (grind only)
(a b : Nat) (h : f a = f b) : a = b
-- @end

-- @preamble gtpre_16028_L16
namespace Ring


open Lean.Grind


variable {α : Type} [Field α]


def pair (a b : α) : α := a + b


def f (a b : α) : α := (a + b - pair a b) / 2
-- @end

-- @problem gt_16028_L16
-- @category grind-tests-defs
-- @uses gtpre_16028_L16
-- @lemmas pair
-- @note grind tests v4.37.0-rc1 tests/elab/grind_16028.lean:16
(a b : α) : pair a b = pair b a
-- @end

-- @preamble gtpre_16032_L24
def Holds (p : Nat → Prop) (a : Nat) := ∃ b, b = a ∧ p b


axiom holds_iff_xax (p : Nat → Prop) (a : Nat) : Holds p a ↔ ∃ b, b = a ∧ p b
@[grind =] theorem holds_iff (p : Nat → Prop) (a : Nat) : Holds p a ↔ ∃ b, b = a ∧ p b := by
  first | exact holds_iff_xax (p := p) (a := a) | exact holds_iff_xax | (apply holds_iff_xax <;> assumption)
-- @end

-- @problem gt_16032_L24
-- @category grind-tests-defs
-- @uses gtpre_16032_L24
-- @lemmas holds_iff
-- @note grind tests v4.37.0-rc1 tests/elab/grind_16032.lean:24 (grind only)
(p : Nat → Prop) (a : Nat) : Holds p a ↔ p a
-- @end

-- @preamble gtpre_16034_L25
def f (x : Nat) := x

def g (x : Nat) := x


axiom gf_eq_xax (x : Nat) : g (f x) = g x
theorem gf_eq (x : Nat) : g (f x) = g x := by
  first | exact gf_eq_xax (x := x) | exact gf_eq_xax | (apply gf_eq_xax <;> assumption)

axiom g_iff_xax (x : Nat) : g x = 0 ↔ x = 0
theorem g_iff (x : Nat) : g x = 0 ↔ x = 0 := by
  first | exact g_iff_xax (x := x) | exact g_iff_xax | (apply g_iff_xax <;> assumption)

attribute [grind =] gf_eq
-- @end

-- @problem gt_16034_L25
-- @category grind-tests-defs
-- @uses gtpre_16034_L25
-- @lemmas gf_eq, g_iff
-- @note grind tests v4.37.0-rc1 tests/elab/grind_16034.lean:25 (grind only)
(x : Nat) : f x = 0 ↔ g x = 0
-- @end

-- @preamble gtpre_16037_L47
variable {l₁ l₂ : List α} (h : l₁ <:+: l₂) {hne : l₂ ≠ []} (hl : l₂.head hne ∈ l₁) (hnd : l₂.Nodup)
-- @end

-- @problem gt_16037_L47
-- @category grind-tests-defs
-- @uses gtpre_16037_L47
-- @lemmas List.IsInfix.mem, List.head_eq_getElem, List.nodup_iff_pairwise_ne, List.IsInfix, List.IsPrefix.length_le, List.length_pos_of_mem, List.pairwise_append, List.length_append, List.append_assoc, List.head_append, List.mem_append, List.nil_of_isEmpty, List.prefix_append, List.getElem_mem
-- @note grind tests v4.37.0-rc1 tests/elab/grind_16037.lean:47 (grind only)
: l₁ <+: l₂
-- @end

-- @preamble gtpre_16168_L7
def p (s : Nat × Bool) : Nat := match s with | (_, true) => 0 | _ => 1
-- @end

-- @problem gt_16168_L7
-- @category grind-tests-defs
-- @uses gtpre_16168_L7
-- @lemmas p
-- @note grind tests v4.37.0-rc1 tests/elab/grind_16168.lean:7
: p (3, false) = 1
-- @end

-- @preamble gtpre_16168_L21
def p (s : Nat × Bool) : Nat := match s with | (_, true) => 0 | _ => 1

axiom t₁_xax : p (3, false) = 1
theorem t₁ : p (3, false) = 1 := by
  first | exact t₁_xax  | exact t₁_xax | (apply t₁_xax <;> assumption)

def f₀ (x : Nat) := match (x, 1) with | (a, 0) => a | _ => 7

axiom t₂_xax : f₀ 3 = 7
theorem t₂ : f₀ 3 = 7 := by
  first | exact t₂_xax  | exact t₂_xax | (apply t₂_xax <;> assumption)

def f₂ (x : Nat) (y : UInt8) : Nat := match (x, y) with | (a, 0) => a | _ => 7

axiom t₃_xax : f₂ 3 1 = 7
theorem t₃ : f₂ 3 1 = 7 := by
  first | exact t₃_xax  | exact t₃_xax | (apply t₃_xax <;> assumption)

def q (s : Bool × Nat) : Nat := match s with | (true, _) => 0 | _ => 1

axiom t₄_xax : q (false, 3) = 1
theorem t₄ : q (false, 3) = 1 := by
  first | exact t₄_xax  | exact t₄_xax | (apply t₄_xax <;> assumption)

def g (x : Nat) := match (1, x) with | (0, a) => a | _ => 7
-- @end

-- @problem gt_16168_L21
-- @category grind-tests-defs
-- @uses gtpre_16168_L21
-- @lemmas g
-- @note grind tests v4.37.0-rc1 tests/elab/grind_16168.lean:21
: g 3 = 7
-- @end

-- @problem gt_9467_L2
-- @category grind-tests-arith
-- @note grind tests v4.37.0-rc1 tests/elab/grind_9467.lean:2
(x y : Nat) : (x : Int) - (y : Int) = 0 → x = y
-- @end

-- @preamble gtpre_9830_L12
abbrev F : Fin 3 → Nat
| 0 => 0
| 1 => 1
| 2 => 2


abbrev Pairwise (r : α → α → Prop) :=
  ∀ ⦃i j⦄, i ≠ j → r i j


abbrev onFun (f : β → β → φ) (g : α → β) : α → α → φ := fun x y => f (g x) (g y)
-- @end

-- @problem gt_9830_L12
-- @category grind-tests-defs
-- @uses gtpre_9830_L12
-- @note grind tests v4.37.0-rc1 tests/elab/grind_9830.lean:12
: Pairwise (onFun (fun a b => a + b < 10) fun x ↦ F x)
-- @end

-- @preamble gtpre_append_issue_L7
reset_grind_attrs%

attribute [grind] List.length_cons List.length_nil List.length_append

attribute [grind] List.nil_append List.getElem_cons

attribute [grind] List.eq_nil_of_length_eq_zero List.getElem_append_right
-- @end

-- @problem gt_append_issue_L7
-- @category grind-tests-list
-- @uses gtpre_append_issue_L7
-- @lemmas List.length_cons, List.length_nil, List.length_append, List.nil_append, List.getElem_cons, List.eq_nil_of_length_eq_zero, List.getElem_append_right
-- @note grind tests v4.37.0-rc1 tests/elab/grind_append_issue.lean:7
{l : List α} {a : α} {i : Nat} (h : i = l.length) (w) :
    (l ++ [a])[i]'w = a
-- @end

-- @preamble gtpre_assoc_L7
axiom α : Type

@[instance] axiom xax_inst_1 : Mul α

axiom assoc_xax {a b c : α} : (a * b) * c = a * (b * c)
@[grind _=_] theorem assoc {a b c : α} : (a * b) * c = a * (b * c) := by
  first | exact assoc_xax (a := a) (b := b) (c := c) | exact assoc_xax | (apply assoc_xax <;> assumption)
-- @end

-- @problem gt_assoc_L7
-- @category grind-tests-defs
-- @uses gtpre_assoc_L7
-- @lemmas assoc
-- @note grind tests v4.37.0-rc1 tests/elab/grind_assoc.lean:7
{a b c : α} : (a * b) * c = a * (b * c)
-- @end

-- @preamble gtpre_assoc_L30
axiom α : Type

@[instance] axiom xax_inst_2 : Mul α

axiom assoc_xax {a b c : α} : (a * b) * c = a * (b * c)
@[grind _=_] theorem assoc {a b c : α} : (a * b) * c = a * (b * c) := by
  first | exact assoc_xax (a := a) (b := b) (c := c) | exact assoc_xax | (apply assoc_xax <;> assumption)
-- @end

-- @problem gt_assoc_L30
-- @category grind-tests-defs
-- @uses gtpre_assoc_L30
-- @lemmas assoc
-- @note grind tests v4.37.0-rc1 tests/elab/grind_assoc.lean:30
{a1 : α} (_ : (((((a1 * a2) * a3) * a4) * a5) * a6) = b1 * (b2 * (b3 * (b4 * b5)))) (_ : ((((b1 * b2) * b3) * b4) * b5) = c1 * (c2 * (c3 * c4))) (_ : (((c1 * c2) * c3) * c4) = d1 * (d2 * d3)) (_ : ((d1 * d2) * d3) = e1 * e2) (_ : (e1 * e2) = f1) : a1 * (a2 * (a3 * (a4 * (a5 * a6)))) = f1
-- @end

-- @preamble gtpre_beta_L7
def f (x : Nat) : Nat → Nat → Nat :=
  match x with
  | 0 => fun _ _ => 0
  | _+1 => fun a b => a + b
-- @end

-- @problem gt_beta_L7
-- @category grind-tests-defs
-- @uses gtpre_beta_L7
-- @lemmas f
-- @note grind tests v4.37.0-rc1 tests/elab/grind_beta.lean:7
: f 0 b c = 0
-- @end

-- @preamble gtpre_beta_L72
def f (x : Nat) : Nat → Nat → Nat :=
  match x with
  | 0 => fun _ _ => 0
  | _+1 => fun a b => a + b


opaque bla : Nat → Nat → Nat → Nat
-- @end

-- @problem gt_beta_L72
-- @category grind-tests-defs
-- @uses gtpre_beta_L72
-- @note grind tests v4.37.0-rc1 tests/elab/grind_beta.lean:72
(f : Nat → Nat → Nat) : f a = (fun x : Nat => x + 5) → f a 2 > 5
-- @end

-- @preamble gtpre_bigstep_L36
section

abbrev Variable := String


def State := Variable → Nat


inductive Stmt : Type where
  | skip : Stmt
  | assign : Variable → (State → Nat) → Stmt
  | seq : Stmt → Stmt → Stmt
  | ifThenElse : (State → Prop) → Stmt → Stmt → Stmt
  | whileDo : (State → Prop) → Stmt → Stmt


infix:60 ";; " => Stmt.seq


export Stmt (skip assign seq ifThenElse whileDo)


set_option quotPrecheck false in
notation s:70 "[" x:70 "↦" n:70 "]" => (fun v ↦ if v = x then n else s v)


inductive BigStep : Stmt → State → State → Prop where
  | skip (s : State) : BigStep skip s s
  | assign (x : Variable) (a : State → Nat) (s : State) : BigStep (assign x a) s (s[x ↦ a s])
  | seq {S T : Stmt} {s t u : State} (hS : BigStep S s t) (hT : BigStep T t u) :
    BigStep (S;; T) s u
  | ite_true {B : State → Prop} {s t : State} (hcond : B s) (S T : Stmt) (hbody : BigStep S s t) :
    BigStep (ifThenElse B S T) s t
  | ite_false {B : State → Prop} {s t : State} (hcond : ¬ B s) (S T : Stmt) (hbody : BigStep T s t) :
    BigStep (ifThenElse B S T) s t
  | while_true {B S s t u} (hcond : B s) (hbody : BigStep S s t) (hrest : BigStep (whileDo B S) t u) :
    BigStep (whileDo B S) s u
  | while_false {B S s} (hcond : ¬ B s) : BigStep (whileDo B S) s s


notation:55 "(" S:55 "," s:55 ")" " ==> " t:55 => BigStep S s t
-- @end

-- @problem gt_bigstep_L36
-- @category grind-tests-defs
-- @uses gtpre_bigstep_L36
-- @lemmas BigStep
-- @note grind tests v4.37.0-rc1 tests/elab/grind_bigstep.lean:36
{B S T s t} (hcond : B s) : (ifThenElse B S T, s) ==> t → (S, s) ==> t
-- @end

-- @preamble gtpre_bintree_L65
reset_grind_attrs%


attribute [grind] List.append_assoc List.cons_append List.nil_append


inductive Tree (β : Type v) where
  | leaf
  | node (left : Tree β) (key : Nat) (value : β) (right : Tree β)
  deriving Repr


def Tree.contains (t : Tree β) (k : Nat) : Bool :=
  match t with
  | leaf => false
  | node left key _ right =>
    if k < key then
      left.contains k
    else if key < k then
      right.contains k
    else
      true


def Tree.find? (t : Tree β) (k : Nat) : Option β :=
  match t with
  | leaf => none
  | node left key value right =>
    if k < key then
      left.find? k
    else if key < k then
      right.find? k
    else
      some value


def Tree.insert (t : Tree β) (k : Nat) (v : β) : Tree β :=
  match t with
  | leaf => node leaf k v leaf
  | node left key value right =>
    if k < key then
      node (left.insert k v) key value right
    else if key < k then
      node left key value (right.insert k v)
    else
      node left k v right


def Tree.toList (t : Tree β) : List (Nat × β) :=
  match t with
  | leaf => []
  | node l k v r => l.toList ++ [(k, v)] ++ r.toList


def Tree.toListTR (t : Tree β) : List (Nat × β) :=
  go t []

where
  go (t : Tree β) (acc : List (Nat × β)) : List (Nat × β) :=
    match t with
    | leaf => acc
    | node l k v r => go l ((k, v) :: go r acc)


axiom Tree.toList_eq_toListTR_xax (t : Tree β)
        : t.toList = t.toListTR
theorem Tree.toList_eq_toListTR (t : Tree β)
        : t.toList = t.toListTR := by
  first | exact Tree.toList_eq_toListTR_xax (t := t) | exact Tree.toList_eq_toListTR_xax | (apply Tree.toList_eq_toListTR_xax <;> assumption)

where
  go (t : Tree β) (acc : List (Nat × β))
     : toListTR.go t acc = t.toList ++ acc := by
    induction t generalizing acc <;> grind [toListTR.go, toList]
-- @end

-- @problem gt_bintree_L65
-- @category grind-tests-list
-- @uses gtpre_bintree_L65
-- @lemmas toList_eq_toListTR, List.append_assoc, List.cons_append, List.nil_append
-- @note grind tests v4.37.0-rc1 tests/elab/grind_bintree.lean:65
: @Tree.toList = @Tree.toListTR
-- @end

-- @preamble gtpre_canon_bug_L7
open List


attribute [grind =] getElem_cons_zero

attribute [grind =] getElem?_cons_zero
-- @end

-- @problem gt_canon_bug_L7
-- @category grind-tests-list
-- @uses gtpre_canon_bug_L7
-- @lemmas getElem_cons_zero, getElem?_cons_zero
-- @note grind tests v4.37.0-rc1 tests/elab/grind_canon_bug.lean:7
(h : (a :: t)[0]? = some b) : (a :: t)[0] = b
-- @end

-- @preamble gtpre_casting_issue_L5
@[grind] def codelen (c: List Bool) : Int := c.length
-- @end

-- @problem gt_casting_issue_L5
-- @category grind-tests-list
-- @uses gtpre_casting_issue_L5
-- @lemmas codelen
-- @note grind tests v4.37.0-rc1 tests/elab/grind_casting_issue.lean:5
: codelen [] = 0
-- @end

-- @preamble gtpre_congr1_L49
set_option warningAsError false

opaque f {α : Type} : α → α → α := fun a _ => a

opaque g : Nat → Nat


namespace Ex1

opaque f (a b : Nat) : a > b → Nat

opaque g : Nat → Nat
-- @end

-- @problem gt_congr1_L49
-- @category grind-tests-defs
-- @uses gtpre_congr1_L49
-- @note grind tests v4.37.0-rc1 tests/elab/grind_congr1.lean:49
(a₁ a₂ b₁ b₂ c d : Nat)
        (H₁ : a₁ > b₁)
        (H₂ : a₂ > b₂) :
        a₁ = c → a₂ = c →
        b₁ = d → d  = b₂ →
        g (g (f a₁ b₁ H₁)) = g (g (f a₂ b₂ H₂))
-- @end

-- @preamble gtpre_congr_hash_issue_L7
opaque f : Nat → Nat

opaque g : (Nat → Nat) → Prop
-- @end

-- @problem gt_congr_hash_issue_L7
-- @category grind-tests-defs
-- @uses gtpre_congr_hash_issue_L7
-- @note grind tests v4.37.0-rc1 tests/elab/grind_congr_hash_issue.lean:7
: f a = x →
      -- At this point `f` has not been internalized
      g f →
      -- Since `f` has now occurred as the argument of `f`, it is internalized
      f b = y →
      -- The congruence hash for `f a` must not depend on whether `f` has been internalized or not
      b = a →
      x = y
-- @end

-- @problem gt_congr_over_applied_L2
-- @category grind-tests-euf
-- @note grind tests v4.37.0-rc1 tests/elab/grind_congr_over_applied.lean:2
{g : (Int → Bool) → Int → Bool} {f : Int → Bool} {a b : Int} (hab : a = b) :
    Nat.repeat g 1 f a = Nat.repeat g 1 f b
-- @end

-- @preamble gtpre_constProp_L300
reset_grind_attrs%

section -- TODO: remove after we fix congr_eq

attribute [grind cases] Or

attribute [grind =] List.length_nil List.length_cons Option.getD


abbrev Var := String


inductive Val where
  | int  (i : Int)
  | bool (b : Bool)
  deriving DecidableEq, Repr


instance : Coe Bool Val where
  coe b := .bool b


instance : OfNat Val n where
  ofNat := .int n


inductive BinOp where
  | eq | and | lt | add | sub
  deriving Repr


inductive UnaryOp where
  | not
  deriving Repr


inductive Expr where
  | val (v : Val)
  | var (x : Var)
  | bin (lhs : Expr) (op : BinOp) (rhs : Expr)
  | una (op : UnaryOp) (arg : Expr)
  deriving Repr


@[simp, grind =] def BinOp.eval : BinOp → Val → Val → Option Val
  | .eq,  v₁,        v₂      => some (.bool (v₁ = v₂))
  | .and, .bool b₁, .bool b₂ => some (.bool (b₁ && b₂))
  | .lt,  .int i₁,  .int i₂  => some (.bool (i₁ < i₂))
  | .add, .int i₁,  .int i₂  => some (.int (i₁ + i₂))
  | .sub, .int i₁,  .int i₂  => some (.int (i₁ - i₂))
  | _,    _,        _        => none


@[simp, grind =] def UnaryOp.eval : UnaryOp → Val → Option Val
  | .not, .bool b => some (.bool !b)
  | _,    _       => none


inductive Stmt where
  | skip
  | assign (x : Var) (e : Expr)
  | seq    (s₁ s₂ : Stmt)
  | ite    (c : Expr) (e t : Stmt)
  | while  (c : Expr) (b : Stmt)


infix:150 " ::= " => Stmt.assign

infixr:130 ";; "   => Stmt.seq


abbrev State := List (Var × Val)


@[simp] def State.update (σ : State) (x : Var) (v : Val) : State :=
  match σ with
  | [] => [(x, v)]
  | (y, w)::σ => if x = y then (x, v)::σ else (y, w) :: update σ x v


@[simp] def State.find? (σ : State) (x : Var) : Option Val :=
  match σ with
  | [] => none
  | (y, v) :: σ => if x = y then some v else find? σ x


def State.get (σ : State) (x : Var) : Val :=
  σ.find? x |>.getD (.int 0)


@[simp] def State.erase (σ : State) (x : Var) : State :=
  match σ with
  | [] => []
  | (y, v) :: σ => if x = y then erase σ x else (y, v) :: erase σ x


section

attribute [local grind] State.update State.find? State.get State.erase


axiom State.find?_nil_xax (x : Var) : find? [] x = none
@[simp, grind =] theorem State.find?_nil (x : Var) : find? [] x = none := by
  first | exact State.find?_nil_xax (x := x) | exact State.find?_nil_xax | (apply State.find?_nil_xax <;> assumption)

axiom State.find?_update_self_xax (σ : State) (x : Var) (v : Val) : (σ.update x v).find? x = some v
@[simp] theorem State.find?_update_self (σ : State) (x : Var) (v : Val) : (σ.update x v).find? x = some v := by
  first | exact State.find?_update_self_xax (σ := σ) (x := x) (v := v) | exact State.find?_update_self_xax | (apply State.find?_update_self_xax <;> assumption)

axiom State.find?_update_xax (σ : State) (v : Val) (h : x ≠ z) : (σ.update x v).find? z = σ.find? z
@[simp] theorem State.find?_update (σ : State) (v : Val) (h : x ≠ z) : (σ.update x v).find? z = σ.find? z := by
  first | exact State.find?_update_xax (σ := σ) (v := v) (h := h) | exact State.find?_update_xax | (apply State.find?_update_xax <;> assumption)

axiom State.find?_update_eq_xax (σ : State) (v : Val)
    : (σ.update x v).find? z = if x = z then some v else σ.find? z
@[grind =] theorem State.find?_update_eq (σ : State) (v : Val)
    : (σ.update x v).find? z = if x = z then some v else σ.find? z := by
  first | exact State.find?_update_eq_xax (σ := σ) (v := v) | exact State.find?_update_eq_xax | (apply State.find?_update_eq_xax <;> assumption)

axiom State.get_of_find?_xax {σ : State} (h : σ.find? x = some v) : σ.get x = v
@[grind] theorem State.get_of_find? {σ : State} (h : σ.find? x = some v) : σ.get x = v := by
  first | exact State.get_of_find?_xax (σ := σ) (h := h) | exact State.get_of_find?_xax | (apply State.get_of_find?_xax <;> assumption)

axiom State.find?_erase_self_xax (σ : State) (x : Var) : (σ.erase x).find? x = none
@[simp] theorem State.find?_erase_self (σ : State) (x : Var) : (σ.erase x).find? x = none := by
  first | exact State.find?_erase_self_xax (σ := σ) (x := x) | exact State.find?_erase_self_xax | (apply State.find?_erase_self_xax <;> assumption)

axiom State.find?_erase_xax (σ : State) (h : x ≠ z) : (σ.erase x).find? z = σ.find? z
@[simp] theorem State.find?_erase (σ : State) (h : x ≠ z) : (σ.erase x).find? z = σ.find? z := by
  first | exact State.find?_erase_xax (σ := σ) (h := h) | exact State.find?_erase_xax | (apply State.find?_erase_xax <;> assumption)

axiom State.find?_erase_eq_xax (σ : State)
    : (σ.erase x).find? z = if x = z then none else σ.find? z
@[simp, grind =] theorem State.find?_erase_eq (σ : State)
    : (σ.erase x).find? z = if x = z then none else σ.find? z := by
  first | exact State.find?_erase_eq_xax (σ := σ) | exact State.find?_erase_eq_xax | (apply State.find?_erase_eq_xax <;> assumption)

axiom State.length_erase_le_xax (σ : State) (x : Var) : (σ.erase x).length ≤ σ.length
theorem State.length_erase_le (σ : State) (x : Var) : (σ.erase x).length ≤ σ.length := by
  first | exact State.length_erase_le_xax (σ := σ) (x := x) | exact State.length_erase_le_xax | (apply State.length_erase_le_xax <;> assumption)

grind_pattern State.length_erase_le => (σ.erase x).length


def State.length_erase_lt (σ : State) (x : Var) : (σ.erase x).length < σ.length.succ := by
  grind


end


syntax ident " ↦ " term : term


macro_rules
  | `($id:ident ↦ $v:term) => `(($(Lean.quote id.getId.toString), $v:term))


@[simp, grind =] def Expr.eval (σ : State) : Expr → Option Val
  | val v   => some v
  | var x   => σ.get x
  | bin lhs op rhs => match lhs.eval σ, rhs.eval σ with
    | some v₁, some v₂ => op.eval v₁ v₂  -- BinOp.eval : BinOp → Val → Val → Option Val
    | _,       _       => none
  | una op arg => match arg.eval σ with
    | some v => op.eval v
    | _      => none


@[simp, grind =] def evalTrue  (c : Expr) (σ : State) : Prop := c.eval σ = some (Val.bool true)

@[simp, grind =] def evalFalse (c : Expr) (σ : State) : Prop := c.eval σ = some (Val.bool false)


section

set_option hygiene false -- HACK: allow forward reference in notation

local notation:60 "(" σ ", " s ")"  " ⇓ " σ':60 => Bigstep σ s σ'


inductive Bigstep : State → Stmt → State → Prop where
  | skip : (σ, .skip) ⇓ σ
  | assign: e.eval σ = some v → (σ,  x ::= e) ⇓ σ.update x v
  | seq : (σ₁, s₁) ⇓ σ₂ → (σ₂, s₂) ⇓ σ₃ → (σ₁, s₁ ;; s₂) ⇓ σ₃
  | ifTrue : evalTrue c σ₁ → (σ₁, t) ⇓ σ₂ → (σ₁, .ite c t e) ⇓ σ₂
  | ifFalse : evalFalse c σ₁ → (σ₁, e) ⇓ σ₂ → (σ₁, .ite c t e) ⇓ σ₂
  | whileTrue : evalTrue c σ₁ → (σ₁, b) ⇓ σ₂ → (σ₂, .while c b) ⇓ σ₃ → (σ₁, .while c b) ⇓ σ₃
  | whileFalse : evalFalse c σ → (σ, .while c b) ⇓ σ


end


notation:60 "(" σ ", " s ")"  " ⇓ " σ':60 => Bigstep σ s σ'


axiom Bigstem.det_xax (h₁ : (σ, s) ⇓ σ₁) (h₂ : (σ, s) ⇓ σ₂) : σ₁ = σ₂
theorem Bigstem.det (h₁ : (σ, s) ⇓ σ₁) (h₂ : (σ, s) ⇓ σ₂) : σ₁ = σ₂ := by
  first | exact Bigstem.det_xax (h₁ := h₁) (h₂ := h₂) | exact Bigstem.det_xax | (apply Bigstem.det_xax <;> assumption)

abbrev EvalM := ExceptT String (StateM State)


def evalExpr (e : Expr) : EvalM Val := do
  match e.eval (← get) with
  | some v => return v
  | none => throw "failed to evaluate"


@[simp, grind =] def Stmt.eval (stmt : Stmt) (fuel : Nat := 100) : EvalM Unit := do
  match fuel with
  | 0 => throw "out of fuel"
  | fuel+1 =>
    match stmt with
    | skip        => return ()
    | assign x e  => let v ← evalExpr e; modify fun s => s.update x v
    | seq s₁ s₂   => s₁.eval fuel; s₂.eval fuel
    | ite c e t   =>
      match (← evalExpr c) with
      | .bool true  => e.eval fuel
      | .bool false => t.eval fuel
      | _ => throw "Boolean expected"
    | .while c b =>
      match (← evalExpr c) with
      | .bool true  => b.eval fuel; stmt.eval fuel
      | .bool false => return ()
      | _ => throw "Boolean expected"


@[simp, grind =] def BinOp.simplify : BinOp → Expr → Expr → Expr
  | .eq,  .val v₁,  .val  v₂ => .val (.bool (v₁ = v₂))
  | .and, .val (.bool a), .val (.bool b) => .val (.bool (a && b))
  | .lt,  .val (.int a),  .val (.int b)  => .val (.bool (a < b))
  | .add, .val (.int a), .val (.int b) => .val (.int (a + b))
  | .sub, .val (.int a), .val (.int b) => .val (.int (a - b))
  | op, a, b => .bin a op b


@[simp, grind =] def UnaryOp.simplify : UnaryOp → Expr → Expr
  | .not, .val (.bool b) => .val (.bool !b)
  | op, a => .una op a


@[simp, grind =] def Expr.simplify : Expr → Expr
  | bin lhs op rhs => op.simplify lhs.simplify rhs.simplify
  | una op arg => op.simplify arg.simplify
  | e => e


axiom BinaryOp.simplify_eval_xax (op : BinOp) : (op.simplify a b).eval σ = (Expr.bin a op b).eval σ
@[grind] theorem BinaryOp.simplify_eval (op : BinOp) : (op.simplify a b).eval σ = (Expr.bin a op b).eval σ := by
  first | exact BinaryOp.simplify_eval_xax (op := op) | exact BinaryOp.simplify_eval_xax | (apply BinaryOp.simplify_eval_xax <;> assumption)

axiom UnaryOp.simplify_eval_xax (op : UnaryOp) : (op.simplify a).eval σ = (Expr.una op a).eval σ
@[grind] theorem UnaryOp.simplify_eval (op : UnaryOp) : (op.simplify a).eval σ = (Expr.una op a).eval σ := by
  first | exact UnaryOp.simplify_eval_xax (op := op) | exact UnaryOp.simplify_eval_xax | (apply UnaryOp.simplify_eval_xax <;> assumption)

axiom Expr.eval_simplify_xax (e : Expr) : e.simplify.eval σ = e.eval σ
@[simp, grind =] theorem Expr.eval_simplify (e : Expr) : e.simplify.eval σ = e.eval σ := by
  first | exact Expr.eval_simplify_xax (e := e) | exact Expr.eval_simplify_xax | (apply Expr.eval_simplify_xax <;> assumption)

@[simp, grind =] def Stmt.simplify : Stmt → Stmt
  | skip => skip
  | assign x e => assign x e.simplify
  | seq s₁ s₂ => seq s₁.simplify s₂.simplify
  | ite c e t =>
    match c.simplify with
    | .val (.bool true) => e.simplify
    | .val (.bool false) => t.simplify
    | c' => ite c' e.simplify t.simplify
  | .while c b =>
    match c.simplify with
    | .val (.bool false) => skip
    | c' => .while c' b.simplify


axiom Stmt.simplify_correct_xax (h : (σ, s) ⇓ σ') : (σ, s.simplify) ⇓ σ'
theorem Stmt.simplify_correct (h : (σ, s) ⇓ σ') : (σ, s.simplify) ⇓ σ' := by
  first | exact Stmt.simplify_correct_xax (h := h) | exact Stmt.simplify_correct_xax | (apply Stmt.simplify_correct_xax <;> assumption)

@[simp, grind =] def Expr.constProp (e : Expr) (σ : State) : Expr :=
  match e with
  | val v => val v
  | var x => match σ.find? x with
    | some v => val v
    | none   => var x
  | bin lhs op rhs => bin (lhs.constProp σ) op (rhs.constProp σ)
  | una op arg => una op (arg.constProp σ)


axiom Expr.constProp_nil_xax (e : Expr) : e.constProp [] = e
@[simp, grind =] theorem Expr.constProp_nil (e : Expr) : e.constProp [] = e := by
  first | exact Expr.constProp_nil_xax (e := e) | exact Expr.constProp_nil_xax | (apply Expr.constProp_nil_xax <;> assumption)

@[simp, grind =] def State.join (σ₁ σ₂ : State) : State :=
  match σ₁ with
  | [] => []
  | (x, v) :: σ₁ =>
    let σ₁' := erase σ₁ x -- Must remove duplicates. Alternative design: carry invariant that input state at constProp has no duplicates
    have : (erase σ₁ x).length < σ₁.length.succ := length_erase_lt ..
    match σ₂.find? x with
    | some w => if v = w then (x, v) :: join σ₁' σ₂ else join σ₁' σ₂
    | none => join σ₁' σ₂

termination_by σ₁.length


local notation "⊥" => []


@[simp, grind =] def Stmt.constProp (s : Stmt) (σ : State) : Stmt × State :=
  match s with
  | skip => (skip, σ)
  | assign x e => match (e.constProp σ).simplify with
    | (.val v) => (assign x (.val v), σ.update x v)
    | e'       => (assign x e', σ.erase x)
  | seq s₁ s₂ => match s₁.constProp σ with
    | (s₁', σ₁) => match s₂.constProp σ₁ with
      | (s₂', σ₂) => (seq s₁' s₂', σ₂)
  | ite c s₁ s₂ =>
    match s₁.constProp σ, s₂.constProp σ with
    | (s₁', σ₁), (s₂', σ₂) => (ite (c.constProp σ) s₁' s₂', σ₁.join σ₂)
  | .while c b => (.while (c.constProp ⊥) (b.constProp ⊥).1, ⊥)


def State.le (σ₁ σ₂ : State) : Prop :=
  ∀ ⦃x : Var⦄ ⦃v : Val⦄, σ₁.find? x = some v → σ₂.find? x = some v


infix:50 " ≼ " => State.le


axiom State.le_refl_xax (σ : State) : σ ≼ σ
@[grind] theorem State.le_refl (σ : State) : σ ≼ σ := by
  first | exact State.le_refl_xax (σ := σ) | exact State.le_refl_xax | (apply State.le_refl_xax <;> assumption)

section

attribute [local grind] State.le State.erase State.find? State.update


axiom State.le_trans_xax : σ₁ ≼ σ₂ → σ₂ ≼ σ₃ → σ₁ ≼ σ₃
theorem State.le_trans : σ₁ ≼ σ₂ → σ₂ ≼ σ₃ → σ₁ ≼ σ₃ := by
  first | exact State.le_trans_xax  | exact State.le_trans_xax | (apply State.le_trans_xax <;> assumption)

axiom State.bot_le_xax (σ : State) : ⊥ ≼ σ
@[grind] theorem State.bot_le (σ : State) : ⊥ ≼ σ := by
  first | exact State.bot_le_xax (σ := σ) | exact State.bot_le_xax | (apply State.bot_le_xax <;> assumption)

axiom State.erase_le_cons_xax (h : σ' ≼ σ) : σ'.erase x ≼ ((x, v) :: σ)
theorem State.erase_le_cons (h : σ' ≼ σ) : σ'.erase x ≼ ((x, v) :: σ) := by
  first | exact State.erase_le_cons_xax (h := h) | exact State.erase_le_cons_xax | (apply State.erase_le_cons_xax <;> assumption)

axiom State.cons_le_cons_xax (h : σ' ≼ σ) : (x, v) :: σ' ≼ (x, v) :: σ
theorem State.cons_le_cons (h : σ' ≼ σ) : (x, v) :: σ' ≼ (x, v) :: σ := by
  first | exact State.cons_le_cons_xax (h := h) | exact State.cons_le_cons_xax | (apply State.cons_le_cons_xax <;> assumption)
-- @end

-- @problem gt_constProp_L300
-- @category grind-tests-list
-- @uses gtpre_constProp_L300
-- @lemmas List.length_nil, List.length_cons, Option.getD, BinOp.eval, UnaryOp.eval, State.update, State.find?, State.get, State.erase, State.find?_nil, State.find?_update_eq, State.get_of_find?, State.find?_erase_eq, State.length_erase_le, Expr.eval, evalTrue, evalFalse, Stmt.eval, BinOp.simplify, UnaryOp.simplify, Expr.simplify, BinaryOp.simplify_eval, UnaryOp.simplify_eval, Expr.eval_simplify, Stmt.simplify, Expr.constProp, Expr.constProp_nil, State.join, Stmt.constProp, State.le_refl, State.le, State.bot_le
-- @note grind tests v4.37.0-rc1 tests/elab/grind_constProp.lean:300
(h₁ : σ' ≼ σ) (h₂ : σ.find? x = some v) : (x, v) :: σ' ≼ σ
-- @end

-- @preamble gtpre_constProp_L360
reset_grind_attrs%

section -- TODO: remove after we fix congr_eq

attribute [grind cases] Or

attribute [grind =] List.length_nil List.length_cons Option.getD


abbrev Var := String


inductive Val where
  | int  (i : Int)
  | bool (b : Bool)
  deriving DecidableEq, Repr


instance : Coe Bool Val where
  coe b := .bool b


instance : OfNat Val n where
  ofNat := .int n


inductive BinOp where
  | eq | and | lt | add | sub
  deriving Repr


inductive UnaryOp where
  | not
  deriving Repr


inductive Expr where
  | val (v : Val)
  | var (x : Var)
  | bin (lhs : Expr) (op : BinOp) (rhs : Expr)
  | una (op : UnaryOp) (arg : Expr)
  deriving Repr


@[simp, grind =] def BinOp.eval : BinOp → Val → Val → Option Val
  | .eq,  v₁,        v₂      => some (.bool (v₁ = v₂))
  | .and, .bool b₁, .bool b₂ => some (.bool (b₁ && b₂))
  | .lt,  .int i₁,  .int i₂  => some (.bool (i₁ < i₂))
  | .add, .int i₁,  .int i₂  => some (.int (i₁ + i₂))
  | .sub, .int i₁,  .int i₂  => some (.int (i₁ - i₂))
  | _,    _,        _        => none


@[simp, grind =] def UnaryOp.eval : UnaryOp → Val → Option Val
  | .not, .bool b => some (.bool !b)
  | _,    _       => none


inductive Stmt where
  | skip
  | assign (x : Var) (e : Expr)
  | seq    (s₁ s₂ : Stmt)
  | ite    (c : Expr) (e t : Stmt)
  | while  (c : Expr) (b : Stmt)


infix:150 " ::= " => Stmt.assign

infixr:130 ";; "   => Stmt.seq


abbrev State := List (Var × Val)


@[simp] def State.update (σ : State) (x : Var) (v : Val) : State :=
  match σ with
  | [] => [(x, v)]
  | (y, w)::σ => if x = y then (x, v)::σ else (y, w) :: update σ x v


@[simp] def State.find? (σ : State) (x : Var) : Option Val :=
  match σ with
  | [] => none
  | (y, v) :: σ => if x = y then some v else find? σ x


def State.get (σ : State) (x : Var) : Val :=
  σ.find? x |>.getD (.int 0)


@[simp] def State.erase (σ : State) (x : Var) : State :=
  match σ with
  | [] => []
  | (y, v) :: σ => if x = y then erase σ x else (y, v) :: erase σ x


section

attribute [local grind] State.update State.find? State.get State.erase


axiom State.find?_nil_xax (x : Var) : find? [] x = none
@[simp, grind =] theorem State.find?_nil (x : Var) : find? [] x = none := by
  first | exact State.find?_nil_xax (x := x) | exact State.find?_nil_xax | (apply State.find?_nil_xax <;> assumption)

axiom State.find?_update_self_xax (σ : State) (x : Var) (v : Val) : (σ.update x v).find? x = some v
@[simp] theorem State.find?_update_self (σ : State) (x : Var) (v : Val) : (σ.update x v).find? x = some v := by
  first | exact State.find?_update_self_xax (σ := σ) (x := x) (v := v) | exact State.find?_update_self_xax | (apply State.find?_update_self_xax <;> assumption)

axiom State.find?_update_xax (σ : State) (v : Val) (h : x ≠ z) : (σ.update x v).find? z = σ.find? z
@[simp] theorem State.find?_update (σ : State) (v : Val) (h : x ≠ z) : (σ.update x v).find? z = σ.find? z := by
  first | exact State.find?_update_xax (σ := σ) (v := v) (h := h) | exact State.find?_update_xax | (apply State.find?_update_xax <;> assumption)

axiom State.find?_update_eq_xax (σ : State) (v : Val)
    : (σ.update x v).find? z = if x = z then some v else σ.find? z
@[grind =] theorem State.find?_update_eq (σ : State) (v : Val)
    : (σ.update x v).find? z = if x = z then some v else σ.find? z := by
  first | exact State.find?_update_eq_xax (σ := σ) (v := v) | exact State.find?_update_eq_xax | (apply State.find?_update_eq_xax <;> assumption)

axiom State.get_of_find?_xax {σ : State} (h : σ.find? x = some v) : σ.get x = v
@[grind] theorem State.get_of_find? {σ : State} (h : σ.find? x = some v) : σ.get x = v := by
  first | exact State.get_of_find?_xax (σ := σ) (h := h) | exact State.get_of_find?_xax | (apply State.get_of_find?_xax <;> assumption)

axiom State.find?_erase_self_xax (σ : State) (x : Var) : (σ.erase x).find? x = none
@[simp] theorem State.find?_erase_self (σ : State) (x : Var) : (σ.erase x).find? x = none := by
  first | exact State.find?_erase_self_xax (σ := σ) (x := x) | exact State.find?_erase_self_xax | (apply State.find?_erase_self_xax <;> assumption)

axiom State.find?_erase_xax (σ : State) (h : x ≠ z) : (σ.erase x).find? z = σ.find? z
@[simp] theorem State.find?_erase (σ : State) (h : x ≠ z) : (σ.erase x).find? z = σ.find? z := by
  first | exact State.find?_erase_xax (σ := σ) (h := h) | exact State.find?_erase_xax | (apply State.find?_erase_xax <;> assumption)

axiom State.find?_erase_eq_xax (σ : State)
    : (σ.erase x).find? z = if x = z then none else σ.find? z
@[simp, grind =] theorem State.find?_erase_eq (σ : State)
    : (σ.erase x).find? z = if x = z then none else σ.find? z := by
  first | exact State.find?_erase_eq_xax (σ := σ) | exact State.find?_erase_eq_xax | (apply State.find?_erase_eq_xax <;> assumption)

axiom State.length_erase_le_xax (σ : State) (x : Var) : (σ.erase x).length ≤ σ.length
theorem State.length_erase_le (σ : State) (x : Var) : (σ.erase x).length ≤ σ.length := by
  first | exact State.length_erase_le_xax (σ := σ) (x := x) | exact State.length_erase_le_xax | (apply State.length_erase_le_xax <;> assumption)

grind_pattern State.length_erase_le => (σ.erase x).length


def State.length_erase_lt (σ : State) (x : Var) : (σ.erase x).length < σ.length.succ := by
  grind


end


syntax ident " ↦ " term : term


macro_rules
  | `($id:ident ↦ $v:term) => `(($(Lean.quote id.getId.toString), $v:term))


@[simp, grind =] def Expr.eval (σ : State) : Expr → Option Val
  | val v   => some v
  | var x   => σ.get x
  | bin lhs op rhs => match lhs.eval σ, rhs.eval σ with
    | some v₁, some v₂ => op.eval v₁ v₂  -- BinOp.eval : BinOp → Val → Val → Option Val
    | _,       _       => none
  | una op arg => match arg.eval σ with
    | some v => op.eval v
    | _      => none


@[simp, grind =] def evalTrue  (c : Expr) (σ : State) : Prop := c.eval σ = some (Val.bool true)

@[simp, grind =] def evalFalse (c : Expr) (σ : State) : Prop := c.eval σ = some (Val.bool false)


section

set_option hygiene false -- HACK: allow forward reference in notation

local notation:60 "(" σ ", " s ")"  " ⇓ " σ':60 => Bigstep σ s σ'


inductive Bigstep : State → Stmt → State → Prop where
  | skip : (σ, .skip) ⇓ σ
  | assign: e.eval σ = some v → (σ,  x ::= e) ⇓ σ.update x v
  | seq : (σ₁, s₁) ⇓ σ₂ → (σ₂, s₂) ⇓ σ₃ → (σ₁, s₁ ;; s₂) ⇓ σ₃
  | ifTrue : evalTrue c σ₁ → (σ₁, t) ⇓ σ₂ → (σ₁, .ite c t e) ⇓ σ₂
  | ifFalse : evalFalse c σ₁ → (σ₁, e) ⇓ σ₂ → (σ₁, .ite c t e) ⇓ σ₂
  | whileTrue : evalTrue c σ₁ → (σ₁, b) ⇓ σ₂ → (σ₂, .while c b) ⇓ σ₃ → (σ₁, .while c b) ⇓ σ₃
  | whileFalse : evalFalse c σ → (σ, .while c b) ⇓ σ


end


notation:60 "(" σ ", " s ")"  " ⇓ " σ':60 => Bigstep σ s σ'


axiom Bigstem.det_xax (h₁ : (σ, s) ⇓ σ₁) (h₂ : (σ, s) ⇓ σ₂) : σ₁ = σ₂
theorem Bigstem.det (h₁ : (σ, s) ⇓ σ₁) (h₂ : (σ, s) ⇓ σ₂) : σ₁ = σ₂ := by
  first | exact Bigstem.det_xax (h₁ := h₁) (h₂ := h₂) | exact Bigstem.det_xax | (apply Bigstem.det_xax <;> assumption)

abbrev EvalM := ExceptT String (StateM State)


def evalExpr (e : Expr) : EvalM Val := do
  match e.eval (← get) with
  | some v => return v
  | none => throw "failed to evaluate"


@[simp, grind =] def Stmt.eval (stmt : Stmt) (fuel : Nat := 100) : EvalM Unit := do
  match fuel with
  | 0 => throw "out of fuel"
  | fuel+1 =>
    match stmt with
    | skip        => return ()
    | assign x e  => let v ← evalExpr e; modify fun s => s.update x v
    | seq s₁ s₂   => s₁.eval fuel; s₂.eval fuel
    | ite c e t   =>
      match (← evalExpr c) with
      | .bool true  => e.eval fuel
      | .bool false => t.eval fuel
      | _ => throw "Boolean expected"
    | .while c b =>
      match (← evalExpr c) with
      | .bool true  => b.eval fuel; stmt.eval fuel
      | .bool false => return ()
      | _ => throw "Boolean expected"


@[simp, grind =] def BinOp.simplify : BinOp → Expr → Expr → Expr
  | .eq,  .val v₁,  .val  v₂ => .val (.bool (v₁ = v₂))
  | .and, .val (.bool a), .val (.bool b) => .val (.bool (a && b))
  | .lt,  .val (.int a),  .val (.int b)  => .val (.bool (a < b))
  | .add, .val (.int a), .val (.int b) => .val (.int (a + b))
  | .sub, .val (.int a), .val (.int b) => .val (.int (a - b))
  | op, a, b => .bin a op b


@[simp, grind =] def UnaryOp.simplify : UnaryOp → Expr → Expr
  | .not, .val (.bool b) => .val (.bool !b)
  | op, a => .una op a


@[simp, grind =] def Expr.simplify : Expr → Expr
  | bin lhs op rhs => op.simplify lhs.simplify rhs.simplify
  | una op arg => op.simplify arg.simplify
  | e => e


axiom BinaryOp.simplify_eval_xax (op : BinOp) : (op.simplify a b).eval σ = (Expr.bin a op b).eval σ
@[grind] theorem BinaryOp.simplify_eval (op : BinOp) : (op.simplify a b).eval σ = (Expr.bin a op b).eval σ := by
  first | exact BinaryOp.simplify_eval_xax (op := op) | exact BinaryOp.simplify_eval_xax | (apply BinaryOp.simplify_eval_xax <;> assumption)

axiom UnaryOp.simplify_eval_xax (op : UnaryOp) : (op.simplify a).eval σ = (Expr.una op a).eval σ
@[grind] theorem UnaryOp.simplify_eval (op : UnaryOp) : (op.simplify a).eval σ = (Expr.una op a).eval σ := by
  first | exact UnaryOp.simplify_eval_xax (op := op) | exact UnaryOp.simplify_eval_xax | (apply UnaryOp.simplify_eval_xax <;> assumption)

axiom Expr.eval_simplify_xax (e : Expr) : e.simplify.eval σ = e.eval σ
@[simp, grind =] theorem Expr.eval_simplify (e : Expr) : e.simplify.eval σ = e.eval σ := by
  first | exact Expr.eval_simplify_xax (e := e) | exact Expr.eval_simplify_xax | (apply Expr.eval_simplify_xax <;> assumption)

@[simp, grind =] def Stmt.simplify : Stmt → Stmt
  | skip => skip
  | assign x e => assign x e.simplify
  | seq s₁ s₂ => seq s₁.simplify s₂.simplify
  | ite c e t =>
    match c.simplify with
    | .val (.bool true) => e.simplify
    | .val (.bool false) => t.simplify
    | c' => ite c' e.simplify t.simplify
  | .while c b =>
    match c.simplify with
    | .val (.bool false) => skip
    | c' => .while c' b.simplify


axiom Stmt.simplify_correct_xax (h : (σ, s) ⇓ σ') : (σ, s.simplify) ⇓ σ'
theorem Stmt.simplify_correct (h : (σ, s) ⇓ σ') : (σ, s.simplify) ⇓ σ' := by
  first | exact Stmt.simplify_correct_xax (h := h) | exact Stmt.simplify_correct_xax | (apply Stmt.simplify_correct_xax <;> assumption)

@[simp, grind =] def Expr.constProp (e : Expr) (σ : State) : Expr :=
  match e with
  | val v => val v
  | var x => match σ.find? x with
    | some v => val v
    | none   => var x
  | bin lhs op rhs => bin (lhs.constProp σ) op (rhs.constProp σ)
  | una op arg => una op (arg.constProp σ)


axiom Expr.constProp_nil_xax (e : Expr) : e.constProp [] = e
@[simp, grind =] theorem Expr.constProp_nil (e : Expr) : e.constProp [] = e := by
  first | exact Expr.constProp_nil_xax (e := e) | exact Expr.constProp_nil_xax | (apply Expr.constProp_nil_xax <;> assumption)

@[simp, grind =] def State.join (σ₁ σ₂ : State) : State :=
  match σ₁ with
  | [] => []
  | (x, v) :: σ₁ =>
    let σ₁' := erase σ₁ x -- Must remove duplicates. Alternative design: carry invariant that input state at constProp has no duplicates
    have : (erase σ₁ x).length < σ₁.length.succ := length_erase_lt ..
    match σ₂.find? x with
    | some w => if v = w then (x, v) :: join σ₁' σ₂ else join σ₁' σ₂
    | none => join σ₁' σ₂

termination_by σ₁.length


local notation "⊥" => []


@[simp, grind =] def Stmt.constProp (s : Stmt) (σ : State) : Stmt × State :=
  match s with
  | skip => (skip, σ)
  | assign x e => match (e.constProp σ).simplify with
    | (.val v) => (assign x (.val v), σ.update x v)
    | e'       => (assign x e', σ.erase x)
  | seq s₁ s₂ => match s₁.constProp σ with
    | (s₁', σ₁) => match s₂.constProp σ₁ with
      | (s₂', σ₂) => (seq s₁' s₂', σ₂)
  | ite c s₁ s₂ =>
    match s₁.constProp σ, s₂.constProp σ with
    | (s₁', σ₁), (s₂', σ₂) => (ite (c.constProp σ) s₁' s₂', σ₁.join σ₂)
  | .while c b => (.while (c.constProp ⊥) (b.constProp ⊥).1, ⊥)


def State.le (σ₁ σ₂ : State) : Prop :=
  ∀ ⦃x : Var⦄ ⦃v : Val⦄, σ₁.find? x = some v → σ₂.find? x = some v


infix:50 " ≼ " => State.le


axiom State.le_refl_xax (σ : State) : σ ≼ σ
@[grind] theorem State.le_refl (σ : State) : σ ≼ σ := by
  first | exact State.le_refl_xax (σ := σ) | exact State.le_refl_xax | (apply State.le_refl_xax <;> assumption)

section

attribute [local grind] State.le State.erase State.find? State.update


axiom State.le_trans_xax : σ₁ ≼ σ₂ → σ₂ ≼ σ₃ → σ₁ ≼ σ₃
theorem State.le_trans : σ₁ ≼ σ₂ → σ₂ ≼ σ₃ → σ₁ ≼ σ₃ := by
  first | exact State.le_trans_xax  | exact State.le_trans_xax | (apply State.le_trans_xax <;> assumption)

axiom State.bot_le_xax (σ : State) : ⊥ ≼ σ
@[grind] theorem State.bot_le (σ : State) : ⊥ ≼ σ := by
  first | exact State.bot_le_xax (σ := σ) | exact State.bot_le_xax | (apply State.bot_le_xax <;> assumption)

axiom State.erase_le_cons_xax (h : σ' ≼ σ) : σ'.erase x ≼ ((x, v) :: σ)
theorem State.erase_le_cons (h : σ' ≼ σ) : σ'.erase x ≼ ((x, v) :: σ) := by
  first | exact State.erase_le_cons_xax (h := h) | exact State.erase_le_cons_xax | (apply State.erase_le_cons_xax <;> assumption)

axiom State.cons_le_cons_xax (h : σ' ≼ σ) : (x, v) :: σ' ≼ (x, v) :: σ
theorem State.cons_le_cons (h : σ' ≼ σ) : (x, v) :: σ' ≼ (x, v) :: σ := by
  first | exact State.cons_le_cons_xax (h := h) | exact State.cons_le_cons_xax | (apply State.cons_le_cons_xax <;> assumption)

axiom State.cons_le_of_eq_xax (h₁ : σ' ≼ σ) (h₂ : σ.find? x = some v) : (x, v) :: σ' ≼ σ
theorem State.cons_le_of_eq (h₁ : σ' ≼ σ) (h₂ : σ.find? x = some v) : (x, v) :: σ' ≼ σ := by
  first | exact State.cons_le_of_eq_xax (h₁ := h₁) (h₂ := h₂) | exact State.cons_le_of_eq_xax | (apply State.cons_le_of_eq_xax <;> assumption)

axiom State.erase_le_xax (σ : State) : σ.erase x ≼ σ
@[grind] theorem State.erase_le (σ : State) : σ.erase x ≼ σ := by
  first | exact State.erase_le_xax (σ := σ) | exact State.erase_le_xax | (apply State.erase_le_xax <;> assumption)

axiom State.join_le_left_xax (σ₁ σ₂ : State) : σ₁.join σ₂ ≼ σ₁
@[grind!] theorem State.join_le_left (σ₁ σ₂ : State) : σ₁.join σ₂ ≼ σ₁ := by
  first | exact State.join_le_left_xax (σ₁ := σ₁) (σ₂ := σ₂) | exact State.join_le_left_xax | (apply State.join_le_left_xax <;> assumption)

axiom State.join_le_left_of_xax (h : σ₁ ≼ σ₂) (σ₃ : State) : σ₁.join σ₃ ≼ σ₂
@[grind] theorem State.join_le_left_of (h : σ₁ ≼ σ₂) (σ₃ : State) : σ₁.join σ₃ ≼ σ₂ := by
  first | exact State.join_le_left_of_xax (h := h) (σ₃ := σ₃) | exact State.join_le_left_of_xax | (apply State.join_le_left_of_xax <;> assumption)

axiom State.join_le_right_xax (σ₁ σ₂ : State) : σ₁.join σ₂ ≼ σ₂
@[grind!] theorem State.join_le_right (σ₁ σ₂ : State) : σ₁.join σ₂ ≼ σ₂ := by
  first | exact State.join_le_right_xax (σ₁ := σ₁) (σ₂ := σ₂) | exact State.join_le_right_xax | (apply State.join_le_right_xax <;> assumption)

axiom State.join_le_right_of_xax (h : σ₁ ≼ σ₂) (σ₃ : State) : σ₃.join σ₁ ≼ σ₂
@[grind] theorem State.join_le_right_of (h : σ₁ ≼ σ₂) (σ₃ : State) : σ₃.join σ₁ ≼ σ₂ := by
  first | exact State.join_le_right_of_xax (h := h) (σ₃ := σ₃) | exact State.join_le_right_of_xax | (apply State.join_le_right_of_xax <;> assumption)

axiom not_cons_le_nil_xax : ¬ (x, v) :: σ ≼ []
@[grind] theorem not_cons_le_nil : ¬ (x, v) :: σ ≼ [] := by
  first | exact not_cons_le_nil_xax  | exact not_cons_le_nil_xax | (apply not_cons_le_nil_xax <;> assumption)

axiom State.eq_bot_xax (h : σ ≼ ⊥) : σ = ⊥
theorem State.eq_bot (h : σ ≼ ⊥) : σ = ⊥ := by
  first | exact State.eq_bot_xax (h := h) | exact State.eq_bot_xax | (apply State.eq_bot_xax <;> assumption)

axiom State.erase_le_of_le_cons_xax (h : σ' ≼ (x, v) :: σ) : σ'.erase x ≼ σ
theorem State.erase_le_of_le_cons (h : σ' ≼ (x, v) :: σ) : σ'.erase x ≼ σ := by
  first | exact State.erase_le_of_le_cons_xax (h := h) | exact State.erase_le_of_le_cons_xax | (apply State.erase_le_of_le_cons_xax <;> assumption)

axiom State.erase_le_update_xax (h : σ' ≼ σ) : σ'.erase x ≼ σ.update x v
@[grind ←] theorem State.erase_le_update (h : σ' ≼ σ) : σ'.erase x ≼ σ.update x v := by
  first | exact State.erase_le_update_xax (h := h) | exact State.erase_le_update_xax | (apply State.erase_le_update_xax <;> assumption)

axiom State.update_le_update_xax (h : σ' ≼ σ) : σ'.update x v ≼ σ.update x v
@[grind =>] theorem State.update_le_update (h : σ' ≼ σ) : σ'.update x v ≼ σ.update x v := by
  first | exact State.update_le_update_xax (h := h) | exact State.update_le_update_xax | (apply State.update_le_update_xax <;> assumption)

axiom Expr.eval_constProp_of_sub_xax (e : Expr) (h : σ' ≼ σ) : (e.constProp σ').eval σ = e.eval σ
@[grind! =>] theorem Expr.eval_constProp_of_sub (e : Expr) (h : σ' ≼ σ) : (e.constProp σ').eval σ = e.eval σ := by
  first | exact Expr.eval_constProp_of_sub_xax (e := e) (h := h) | exact Expr.eval_constProp_of_sub_xax | (apply Expr.eval_constProp_of_sub_xax <;> assumption)

axiom Expr.eval_constProp_of_eq_of_sub_xax {e : Expr} (h₂ : σ' ≼ σ) : (e.constProp σ').eval σ = e.eval σ
@[grind =>] theorem Expr.eval_constProp_of_eq_of_sub {e : Expr} (h₂ : σ' ≼ σ) : (e.constProp σ').eval σ = e.eval σ := by
  first | exact Expr.eval_constProp_of_eq_of_sub_xax (e := e) (h₂ := h₂) | exact Expr.eval_constProp_of_eq_of_sub_xax | (apply Expr.eval_constProp_of_eq_of_sub_xax <;> assumption)

axiom Stmt.constProp_sub_xax (h₁ : (σ₁, s) ⇓ σ₂) (h₂ : σ₁' ≼ σ₁) : (s.constProp σ₁').2 ≼ σ₂
@[grind =>] theorem Stmt.constProp_sub (h₁ : (σ₁, s) ⇓ σ₂) (h₂ : σ₁' ≼ σ₁) : (s.constProp σ₁').2 ≼ σ₂ := by
  first | exact Stmt.constProp_sub_xax (h₁ := h₁) (h₂ := h₂) | exact Stmt.constProp_sub_xax | (apply Stmt.constProp_sub_xax <;> assumption)

end


axiom Stmt.constProp_correct_xax (h₁ : (σ₁, s) ⇓ σ₂) (h₂ : σ₁' ≼ σ₁) : (σ₁, (s.constProp σ₁').1) ⇓ σ₂
@[grind] theorem Stmt.constProp_correct (h₁ : (σ₁, s) ⇓ σ₂) (h₂ : σ₁' ≼ σ₁) : (σ₁, (s.constProp σ₁').1) ⇓ σ₂ := by
  first | exact Stmt.constProp_correct_xax (h₁ := h₁) (h₂ := h₂) | exact Stmt.constProp_correct_xax | (apply Stmt.constProp_correct_xax <;> assumption)

@[grind] def Stmt.constPropagation (s : Stmt) : Stmt :=
  (s.constProp ⊥).1
-- @end

-- @problem gt_constProp_L360
-- @category grind-tests-defs
-- @uses gtpre_constProp_L360
-- @lemmas List.length_nil, List.length_cons, Option.getD, BinOp.eval, UnaryOp.eval, State.update, State.find?, State.get, State.erase, State.find?_nil, State.find?_update_eq, State.get_of_find?, State.find?_erase_eq, State.length_erase_le, Expr.eval, evalTrue, evalFalse, Stmt.eval, BinOp.simplify, UnaryOp.simplify, Expr.simplify, BinaryOp.simplify_eval, UnaryOp.simplify_eval, Expr.eval_simplify, Stmt.simplify, Expr.constProp, Expr.constProp_nil, State.join, Stmt.constProp, State.le_refl, State.le, State.bot_le, State.erase_le, State.join_le_left, State.join_le_left_of, State.join_le_right, State.join_le_right_of, not_cons_le_nil, State.erase_le_update, State.update_le_update, Expr.eval_constProp_of_sub, Expr.eval_constProp_of_eq_of_sub, Stmt.constProp_sub, Stmt.constProp_correct, Stmt.constPropagation
-- @note grind tests v4.37.0-rc1 tests/elab/grind_constProp.lean:360
(h : (σ, s) ⇓ σ') : (σ, s.constPropagation) ⇓ σ'
-- @end

-- @preamble gtpre_ctorIdx_L10
set_option warn.sorry false

inductive T where
| con1 : Nat → T
| con2 : T


opaque double (n : Nat) : T := .con2
-- @end

-- @problem gt_ctorIdx_L10
-- @category grind-tests-defs
-- @uses gtpre_ctorIdx_L10
-- @note grind tests v4.37.0-rc1 tests/elab/grind_ctorIdx.lean:10
(heq_1 : double n = .con1 5) : (double n).ctorIdx = 0
-- @end

-- @preamble gtpre_ctorIdx_L145
set_option warn.sorry false

inductive T where
| con1 : Nat → T
| con2 : T


opaque double (n : Nat) : T := .con2


inductive IT : Nat → Type where
| con1 n : IT n
| con2 : IT 0


opaque Nat.double (n : Nat) : Nat := n + n


inductive Vec (α : Type) : Nat → Type where
| nil  : Vec α 0
| cons : {n : Nat} → α → Vec α n → Vec α (Nat.succ n)


inductive EvenVec (α : Type) : (n : Nat) → (n % 2 = 0) → Type where
| nil  : EvenVec α 0 (by rfl)
| cons n p : α → EvenVec α n p → EvenVec α (n + 2) (by grind)


inductive S where
  | mk1 (n : Nat)
  | mk2 (n : Nat) (s : S)
  | mk3 (n : Bool)
  | mk4 (s1 s2 : S)


inductive Fin' : Nat → Type where
| zero : {n : Nat} → Fin' (n + 1)
| succ : {n : Nat} → Fin' n → Fin' (n + 1)
-- @end

-- @problem gt_ctorIdx_L145
-- @category grind-tests-defs
-- @uses gtpre_ctorIdx_L145
-- @note grind tests v4.37.0-rc1 tests/elab/grind_ctorIdx.lean:145
(s : Sum Nat Bool) (h : s = .inr true) : s.ctorIdx = 1
-- @end

-- @problem gt_cutsat_auto_L2
-- @category grind-tests-arith
-- @note grind tests v4.37.0-rc1 tests/elab/grind_cutsat_auto.lean:2
: ∀ x : Int, x > 7 → 2 * x > 14
-- @end

-- @problem gt_cutsat_cooper_L3
-- @category grind-tests-arith
-- @note grind tests v4.37.0-rc1 tests/elab/grind_cutsat_cooper.lean:3
(x y : Int) :
    27 ≤ 11*x + 13*y →
    11*x + 13*y ≤ 45 →
    -10 ≤ 7*x - 9*y →
    7*x - 9*y ≤ 4 → False
-- @end

-- @preamble gtpre_cutsat_cooper_L53
abbrev problem₁ [∀ n, OfNat α n] [Neg α] [Mul α] [Sub α] [Add α] [LE α] (x y : α) : Prop :=
  27 ≤ 11*x + 13*y ∧
  11*x + 13*y ≤ 45 ∧
  -10 ≤ 7*x - 9*y ∧
  7*x - 9*y ≤ 4


axiom ex₁_xax (x y : Int) :
    27 ≤ 13*x + 11*y → 13*x + 11*y ≤ 30 →
    -10 ≤ 9*x - 7*y → 9*x - 7*y ≤ 4 → False
theorem ex₁ (x y : Int) :
    27 ≤ 13*x + 11*y → 13*x + 11*y ≤ 30 →
    -10 ≤ 9*x - 7*y → 9*x - 7*y ≤ 4 → False := by
  first | exact ex₁_xax (x := x) (y := y) | exact ex₁_xax | (apply ex₁_xax <;> assumption)

axiom ex₂_xax (x y : Int) :
    27 ≤ 11*x + 13*y → 11*x + 13*y ≤ 45 →
    -10 ≤ 7*x - 9*y → 7*x - 9*y ≤ 4 → False
theorem ex₂ (x y : Int) :
    27 ≤ 11*x + 13*y → 11*x + 13*y ≤ 45 →
    -10 ≤ 7*x - 9*y → 7*x - 9*y ≤ 4 → False := by
  first | exact ex₂_xax (x := x) (y := y) | exact ex₂_xax | (apply ex₂_xax <;> assumption)

axiom ex₃_xax (x y : Int) :
    5 ≤ x + y → x + 2*y ≤ 14 → 7 ∣ x → 4 ∣ y → y ≥ 4 → False
theorem ex₃ (x y : Int) :
    5 ≤ x + y → x + 2*y ≤ 14 → 7 ∣ x → 4 ∣ y → y ≥ 4 → False := by
  first | exact ex₃_xax (x := x) (y := y) | exact ex₃_xax | (apply ex₃_xax <;> assumption)

axiom ex₄_xax (x y : Int) :
    5 ≤ 2*x + y → 3*x + 2*y ≤ 14 → 7 ∣ x → 4 ∣ y → y ≥ 4 → False
theorem ex₄ (x y : Int) :
    5 ≤ 2*x + y → 3*x + 2*y ≤ 14 → 7 ∣ x → 4 ∣ y → y ≥ 4 → False := by
  first | exact ex₄_xax (x := x) (y := y) | exact ex₄_xax | (apply ex₄_xax <;> assumption)
-- @end

-- @problem gt_cutsat_cooper_L53
-- @category grind-tests-arith
-- @uses gtpre_cutsat_cooper_L53
-- @note grind tests v4.37.0-rc1 tests/elab/grind_cutsat_cooper.lean:53
(x y : Int) : 1 ≤ x + y → 100 ∣ x + y → 100 ≤ x + y
-- @end

-- @preamble gtpre_cutsat_diseq_1_L84
open Int.Internal.Linear
-- @end

-- @problem gt_cutsat_diseq_1_L84
-- @category grind-tests-arith
-- @uses gtpre_cutsat_diseq_1_L84
-- @note grind tests v4.37.0-rc1 tests/elab/grind_cutsat_diseq_1.lean:84
(a b c : Int) : a + 2*b = 0 → c + b = -b → a = c
-- @end

-- @preamble gtpre_cutsat_diseq_2_L5
open Int.Internal.Linear
-- @end

-- @problem gt_cutsat_diseq_2_L5
-- @category grind-tests-arith
-- @uses gtpre_cutsat_diseq_2_L5
-- @note grind tests v4.37.0-rc1 tests/elab/grind_cutsat_diseq_2.lean:5
(a b c : Int) : a + 2*b = 0 → c + b = -b → a = c
-- @end

-- @preamble gtpre_cutsat_diseq_2_L60
open Int.Internal.Linear


axiom ex₁_xax (a b c : Int) : a + 2*b = 0 → c + b = -b → a = c
theorem ex₁ (a b c : Int) : a + 2*b = 0 → c + b = -b → a = c := by
  first | exact ex₁_xax (a := a) (b := b) (c := c) | exact ex₁_xax | (apply ex₁_xax <;> assumption)

axiom ex₂_xax (a b c : Int) : a + 2*b = 0 → a = c → c + b = -b
theorem ex₂ (a b c : Int) : a + 2*b = 0 → a = c → c + b = -b := by
  first | exact ex₂_xax (a := a) (b := b) (c := c) | exact ex₂_xax | (apply ex₂_xax <;> assumption)

axiom ex₃_xax (a b c : Int) : a + b + c = 0 → a = c → b = 4 → c = -2
theorem ex₃ (a b c : Int) : a + b + c = 0 → a = c → b = 4 → c = -2 := by
  first | exact ex₃_xax (a := a) (b := b) (c := c) | exact ex₃_xax | (apply ex₃_xax <;> assumption)

axiom ex₄_xax (a b c d : Int) : a = 2*b + 2*c → a - 2*b - 2*d ≠ 0 → c ≠ d
theorem ex₄ (a b c d : Int) : a = 2*b + 2*c → a - 2*b - 2*d ≠ 0 → c ≠ d := by
  first | exact ex₄_xax (a := a) (b := b) (c := c) (d := d) | exact ex₄_xax | (apply ex₄_xax <;> assumption)

axiom ex₅_xax (a b c : Int) : c = a → a + b ≤ 3 → 2 < b + c → a + b = 3
theorem ex₅ (a b c : Int) : c = a → a + b ≤ 3 → 2 < b + c → a + b = 3 := by
  first | exact ex₅_xax (a := a) (b := b) (c := c) | exact ex₅_xax | (apply ex₅_xax <;> assumption)

axiom ex₆_xax (a b : Int) : 3 ≤ a + b → b + a ≠ 3 → a ≠ 4 - b → a ≠ 5 - b → a ≠ -b + 6 → b + a ≠ 7 → a + b ≠ 8 → b + a < 9 → False
theorem ex₆ (a b : Int) : 3 ≤ a + b → b + a ≠ 3 → a ≠ 4 - b → a ≠ 5 - b → a ≠ -b + 6 → b + a ≠ 7 → a + b ≠ 8 → b + a < 9 → False := by
  first | exact ex₆_xax (a := a) (b := b) | exact ex₆_xax | (apply ex₆_xax <;> assumption)
-- @end

-- @problem gt_cutsat_diseq_2_L60
-- @category grind-tests-arith
-- @uses gtpre_cutsat_diseq_2_L60
-- @note grind tests v4.37.0-rc1 tests/elab/grind_cutsat_diseq_2.lean:60
(a : Int) : a ≠ 1 → a ≠ 2 → 1 ≤ a → a ≤ 2 → False
-- @end

-- @problem gt_cutsat_diseq_cooper_L2
-- @category grind-tests-arith
-- @note grind tests v4.37.0-rc1 tests/elab/grind_cutsat_diseq_cooper.lean:2
(x : Int) : 10 ≤ x → x ≤ 20 → x ≠ 11 → 11 ∣ x → False
-- @end

-- @preamble gtpre_cutsat_div_1_L6
open Int.Internal.Linear
-- @end

-- @problem gt_cutsat_div_1_L6
-- @category grind-tests-arith
-- @uses gtpre_cutsat_div_1_L6
-- @note grind tests v4.37.0-rc1 tests/elab/grind_cutsat_div_1.lean:6
(a : Int) (h₁ : 2 ∣ a) (h₂ : 2 ∣ 2*a + 1 - a) : False
-- @end

-- @preamble gtpre_cutsat_div_1_L83
open Int.Internal.Linear


axiom ex₁_xax (a : Int) (h₁ : 2 ∣ a) (h₂ : 2 ∣ 2*a + 1 - a) : False
theorem ex₁ (a : Int) (h₁ : 2 ∣ a) (h₂ : 2 ∣ 2*a + 1 - a) : False := by
  first | exact ex₁_xax (a := a) (h₁ := h₁) (h₂ := h₂) | exact ex₁_xax | (apply ex₁_xax <;> assumption)

axiom ex₂_xax (a b : Int) (h₀ : 2 ∣ a + 1) (h₁ : 2 ∣ b + a) (h₂ : 2 ∣ b + 2*a) : False
theorem ex₂ (a b : Int) (h₀ : 2 ∣ a + 1) (h₁ : 2 ∣ b + a) (h₂ : 2 ∣ b + 2*a) : False := by
  first | exact ex₂_xax (a := a) (b := b) (h₀ := h₀) (h₁ := h₁) (h₂ := h₂) | exact ex₂_xax | (apply ex₂_xax <;> assumption)

axiom ex₃_xax (a b : Int) (_ : 2 ∣ a + 1) (h₁ : 3 ∣ a + 3*b + a) (h₂ : 2 ∣ 3*b + a + 3 - b) (h₃ : 3 ∣ 3 * b + 2 * a + 1) : False
theorem ex₃ (a b : Int) (_ : 2 ∣ a + 1) (h₁ : 3 ∣ a + 3*b + a) (h₂ : 2 ∣ 3*b + a + 3 - b) (h₃ : 3 ∣ 3 * b + 2 * a + 1) : False := by
  first | exact ex₃_xax (a := a) (b := b) (h₁ := h₁) (h₂ := h₂) (h₃ := h₃) | exact ex₃_xax | (apply ex₃_xax <;> assumption)

axiom ex₄_xax (f : Int → Int) (a b : Int) (_ : 2 ∣ f (f a) + 1) (h₁ : 3 ∣ f (f a) + 3*b + f (f a)) (h₂ : 2 ∣ 3*b + f (f a) + 3 - b) (h₃ : 3 ∣ 3 * b + 2 * f (f a) + 1) : False
theorem ex₄ (f : Int → Int) (a b : Int) (_ : 2 ∣ f (f a) + 1) (h₁ : 3 ∣ f (f a) + 3*b + f (f a)) (h₂ : 2 ∣ 3*b + f (f a) + 3 - b) (h₃ : 3 ∣ 3 * b + 2 * f (f a) + 1) : False := by
  first | exact ex₄_xax (f := f) (a := a) (b := b) (h₁ := h₁) (h₂ := h₂) (h₃ := h₃) | exact ex₄_xax | (apply ex₄_xax <;> assumption)
-- @end

-- @problem gt_cutsat_div_1_L83
-- @category grind-tests-arith
-- @uses gtpre_cutsat_div_1_L83
-- @note grind tests v4.37.0-rc1 tests/elab/grind_cutsat_div_1.lean:83
(x : Nat) (_ : 10 ∣ x) (_ : ¬ 5 ∣ x) : False
-- @end

-- @problem gt_cutsat_div_mod_L2
-- @category grind-tests-arith
-- @note grind tests v4.37.0-rc1 tests/elab/grind_cutsat_div_mod.lean:2
(x y : Int) : x / 2 + y = 3 → x = 5 → y = 1
-- @end

-- @problem gt_cutsat_div_mod_L27
-- @category grind-tests-arith
-- @note grind tests v4.37.0-rc1 tests/elab/grind_cutsat_div_mod.lean:27
(x : Int) : x ≥ 0 → (x + 4) / 2 ≤ x + 2
-- @end

-- @preamble gtpre_cutsat_eq_1_L16
open Int.Internal.Linear
-- @end

-- @problem gt_cutsat_eq_1_L16
-- @category grind-tests-arith
-- @uses gtpre_cutsat_eq_1_L16
-- @note grind tests v4.37.0-rc1 tests/elab/grind_cutsat_eq_1.lean:16
(a b : Int) (_ : 2*a + 3*b = 0) (_ : 2 ∣ 3*b + 1) : False
-- @end

-- @problem gt_cutsat_le_1_L14
-- @category grind-tests-arith
-- @note grind tests v4.37.0-rc1 tests/elab/grind_cutsat_le_1.lean:14
(a : Int) (h₁ : a ≤ 3) (h₂ : a > 5) : False
-- @end

-- @preamble gtpre_cutsat_le_2_L5
open Int.Internal.Linear
-- @end

-- @problem gt_cutsat_le_2_L5
-- @category grind-tests-arith
-- @uses gtpre_cutsat_le_2_L5
-- @note grind tests v4.37.0-rc1 tests/elab/grind_cutsat_le_2.lean:5
(a b c d e : Int) :
    2*a + b ≥ 1 → b ≥ 0 → c ≥ 0 → d ≥ 0 → e ≥ 0
    → a ≥ 3*c → c ≥ 6*e → d - e*5 ≥ 0
    → a + b + 3*c + d + 2*e ≥ 0
-- @end

-- @preamble gtpre_cutsat_loop_L18
axiom mwe_xax {b : Nat} (p : Nat) (x1 x2 : Nat) (hb0 : b ≠ 0) (hab : 0 ∣ b) :
    0 / p ^ x1 ∣ b / p ^ x2
theorem mwe {b : Nat} (p : Nat) (x1 x2 : Nat) (hb0 : b ≠ 0) (hab : 0 ∣ b) :
    0 / p ^ x1 ∣ b / p ^ x2 := by
  first | exact mwe_xax (b := b) (p := p) (x1 := x1) (x2 := x2) (hb0 := hb0) (hab := hab) | exact mwe_xax | (apply mwe_xax <;> assumption)
-- @end

-- @problem gt_cutsat_loop_L18
-- @category grind-tests-arith
-- @uses gtpre_cutsat_loop_L18
-- @note grind tests v4.37.0-rc1 tests/elab/grind_cutsat_loop.lean:18
(b : Nat) (h1 : b ≠ 0) (h2 : 0 ∣ b) : False
-- @end

-- @problem gt_cutsat_natCast_propagation_L2
-- @category grind-tests-arith
-- @note grind tests v4.37.0-rc1 tests/elab/grind_cutsat_natCast_propagation.lean:2
(a b : Nat) : a  = a + b - b
-- @end

-- @problem gt_cutsat_nat_dvd_L2
-- @category grind-tests-arith
-- @note grind tests v4.37.0-rc1 tests/elab/grind_cutsat_nat_dvd.lean:2
(a : Nat) (h₁ : 2 ∣ a) (h₂ : 2 ∣ a + 1) : False
-- @end

-- @problem gt_cutsat_nat_eq_L2
-- @category grind-tests-arith
-- @note grind tests v4.37.0-rc1 tests/elab/grind_cutsat_nat_eq.lean:2
(a b c : Nat) : a = 0 → b = 0 → c ≥ a + b
-- @end

-- @problem gt_cutsat_nat_eq_L44
-- @category grind-tests-arith
-- @note grind tests v4.37.0-rc1 tests/elab/grind_cutsat_nat_eq.lean:44
(x y : Nat) : x + y - x = y
-- @end

-- @problem gt_cutsat_nat_eq_L153
-- @category grind-tests-arith
-- @note grind tests v4.37.0-rc1 tests/elab/grind_cutsat_nat_eq.lean:153
(f : Nat → α) (a b : Nat) : a ≤ b + 1 → a > b → f a = f (b + 1)
-- @end

-- @problem gt_cutsat_omega_L28
-- @category grind-tests-arith
-- @note grind tests v4.37.0-rc1 tests/elab/grind_cutsat_omega.lean:28
{x y : Nat} (_ : 2 * (3 * x) + y * 7 = 5) : False
-- @end

-- @problem gt_cutsat_omega_L57
-- @category grind-tests-arith
-- @note grind tests v4.37.0-rc1 tests/elab/grind_cutsat_omega.lean:57
(h : (1 : Int) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = 0) : False
-- @end

-- @problem gt_cutsat_omega_L135
-- @category grind-tests-arith
-- @note grind tests v4.37.0-rc1 tests/elab/grind_cutsat_omega.lean:135
(ε : Int) (_ : ε > 0) : ε - 2 ≤ ε / 3 + ε / 3 + ε / 3 ∧ ε / 3 + ε / 3 + ε / 3 ≤ ε
-- @end

-- @problem gt_cutsat_omega_L184
-- @category grind-tests-arith
-- @note grind tests v4.37.0-rc1 tests/elab/grind_cutsat_omega.lean:184
(a b : Int) (h : a > 7) (w : b > 2) : a > 0 ↔ b > 0
-- @end

-- @problem gt_cutsat_zero_L2
-- @category grind-tests-arith
-- @note grind tests v4.37.0-rc1 tests/elab/grind_cutsat_zero.lean:2
(hy : y = 0) (hz : z = 0) : 0 = y + z
-- @end

-- @preamble gtpre_decide_bool_issues_L31
reset_grind_attrs%


axiom eq_head_or_mem_tail_of_mem_cons_xax {a b : α} {l : List α} :
    a ∈ b :: l → a = b ∨ a ∈ l
@[grind] theorem eq_head_or_mem_tail_of_mem_cons {a b : α} {l : List α} :
    a ∈ b :: l → a = b ∨ a ∈ l := by
  first | exact eq_head_or_mem_tail_of_mem_cons_xax (a := a) (b := b) (l := l) | exact eq_head_or_mem_tail_of_mem_cons_xax | (apply eq_head_or_mem_tail_of_mem_cons_xax <;> assumption)

attribute [grind] List.mem_cons_self List.mem_cons_of_mem
-- @end

-- @problem gt_decide_bool_issues_L31
-- @category grind-tests-list
-- @uses gtpre_decide_bool_issues_L31
-- @lemmas eq_head_or_mem_tail_of_mem_cons, List.mem_cons_self, List.mem_cons_of_mem
-- @note grind tests v4.37.0-rc1 tests/elab/grind_decide_bool_issues.lean:31
(a b : List Nat) : (a == b && b == a) = (a == b)
-- @end

-- @preamble gtpre_dep_match_overlap_L16
section -- TODO: remove after we fix congr_eq

inductive Vec (α : Type u) : Nat → Type u
  | nil : Vec α 0
  | cons : α → Vec α n → Vec α (n+1)


def h (v w : Vec α n) : Nat :=
  match v, w with
  | _, .cons _ (.cons _ _) => 20
  | .nil, _  => 30
  | _, _    => 40
-- @end

-- @problem gt_dep_match_overlap_L16
-- @category grind-tests-defs
-- @uses gtpre_dep_match_overlap_L16
-- @lemmas h.eq_def, Vec
-- @note grind tests v4.37.0-rc1 tests/elab/grind_dep_match_overlap.lean:16
(a b : Vec α 2) : h a b = 20
-- @end

-- @preamble gtpre_eager_cases_keep_prop_L18
inductive P : Prop
  | a | b


attribute [grind cases eager] P


axiom mkP_xax : P
theorem mkP : P := by
  first | exact mkP_xax  | exact mkP_xax | (apply mkP_xax <;> assumption)
-- @end

-- @problem gt_eager_cases_keep_prop_L18
-- @category grind-tests-defs
-- @uses gtpre_eager_cases_keep_prop_L18
-- @lemmas (mkP)
-- @note grind tests v4.37.0-rc1 tests/elab/grind_eager_cases_keep_prop.lean:18
: P
-- @end

-- @preamble gtpre_eager_cases_keep_prop_L43
inductive P : Prop
  | a | b


attribute [grind cases eager] P


axiom mkP_xax : P
theorem mkP : P := by
  first | exact mkP_xax  | exact mkP_xax | (apply mkP_xax <;> assumption)

inductive Good (n : Nat) : Prop
  | mk (h : 0 < n)


attribute [grind cases eager] Good
-- @end

-- @problem gt_eager_cases_keep_prop_L43
-- @category grind-tests-defs
-- @uses gtpre_eager_cases_keep_prop_L43
-- @note grind tests v4.37.0-rc1 tests/elab/grind_eager_cases_keep_prop.lean:43
(h : ¬P) (hp : P) : False
-- @end

-- @preamble gtpre_ematch1_L193
reset_grind_attrs%

section

attribute [grind =] Array.size_set


attribute [grind =] Array.getElem_set_ne


opaque R : Nat → Nat → Prop

axiom Rtrans_xax (a b c : Nat) : R a b → R b c → R a c
theorem Rtrans (a b c : Nat) : R a b → R b c → R a c := by
  first | exact Rtrans_xax (a := a) (b := b) (c := c) | exact Rtrans_xax | (apply Rtrans_xax <;> assumption)

grind_pattern Rtrans => R a b, R b c


namespace using_grind_fwd


opaque S : Nat → Nat → Prop


end using_grind_fwd


namespace using_grind_bwd


opaque P : Nat → Prop

opaque Q : Nat → Prop

opaque f : Nat → Nat → Nat


end using_grind_bwd


namespace using_grind_fwd2


opaque P : Nat → Prop

opaque Q : Nat → Prop

opaque f : Nat → Nat → Nat


end using_grind_fwd2


namespace using_grind_mixed


opaque P : Nat → Nat → Prop

opaque Q : Nat → Nat → Prop
-- @end

-- @problem gt_ematch1_L193
-- @category grind-tests-defs
-- @uses gtpre_ematch1_L193
-- @lemmas Array.size_set, Array.getElem_set_ne, Rtrans
-- @note grind tests v4.37.0-rc1 tests/elab/grind_ematch1.lean:193
: P a b → Q a c
-- @end

-- @problem gt_ematch_ground_implicit_inst_L2
-- @category grind-tests-euf
-- @note grind tests v4.37.0-rc1 tests/elab/grind_ematch_ground_implicit_inst.lean:2
(a : Nat) : max a a = a
-- @end

-- @preamble gtpre_eq_bwd_L27
axiom dummy_xax (x : Nat) : x = x
theorem dummy (x : Nat) : x = x := by
  first | exact dummy_xax (x := x) | exact dummy_xax | (apply dummy_xax <;> assumption)

axiom α : Type

axiom inv : α → α

axiom mul : α → α → α

axiom one : α

axiom inv_eq_xax {a b : α} (w : mul a b = one) : inv a = b
theorem inv_eq {a b : α} (w : mul a b = one) : inv a = b := by
  first | exact inv_eq_xax (a := a) (b := b) (w := w) | exact inv_eq_xax | (apply inv_eq_xax <;> assumption)

attribute [grind ←=] inv_eq
-- @end

-- @problem gt_eq_bwd_L27
-- @category grind-tests-defs
-- @uses gtpre_eq_bwd_L27
-- @lemmas inv_eq
-- @note grind tests v4.37.0-rc1 tests/elab/grind_eq_bwd.lean:27
{a b : α} (w : mul a b = one) : inv a = b
-- @end

-- @problem gt_eqres_bug_L19
-- @category grind-tests-euf
-- @note grind tests v4.37.0-rc1 tests/elab/grind_eqres_bug.lean:19 (grind only)
(f : Nat → Nat)
    (h : ∀ x y, f x = f y → x = y)
    : f (f a) = f (f b) → a = b
-- @end

-- @preamble gtpre_etaStruct_L4
opaque f (a : Nat) : Nat × Bool
-- @end

-- @problem gt_etaStruct_L4
-- @category grind-tests-defs
-- @uses gtpre_etaStruct_L4
-- @note grind tests v4.37.0-rc1 tests/elab/grind_etaStruct.lean:4
(a b : Nat) : (f a).1 = (f b).1 → (f a).2 = (f b).2 → f a = f b
-- @end

-- @problem gt_funext_lambda_parents_L10
-- @category grind-tests-euf
-- @note grind tests v4.37.0-rc1 tests/elab/grind_funext_lambda_parents.lean:10
(k : Nat → Nat → Nat) (f : (Nat → Nat) → Nat) (g : (Nat → Nat) → Prop) (a b : Nat)
    (_ : g (fun x => k x a)) (h : a = b) : f (fun x => k x a) = f (fun x => k x b)
-- @end

-- @problem gt_funext_lambda_parents_L36
-- @category grind-tests-euf
-- @note grind tests v4.37.0-rc1 tests/elab/grind_funext_lambda_parents.lean:36
(k : Nat → Nat → Nat) (f : (Nat → Nat) → Nat) (a b : Nat)
    (h : a = b) : f (fun x => k x a) = f (fun x => k x b)
-- @end

-- @preamble gtpre_getLast_dropLast_L8
reset_grind_attrs%

open List


axiom length_pos_of_ne_nil_xax {l : List α} (h : l ≠ []) : 0 < l.length
theorem length_pos_of_ne_nil {l : List α} (h : l ≠ []) : 0 < l.length := by
  first | exact length_pos_of_ne_nil_xax (l := l) (h := h) | exact length_pos_of_ne_nil_xax | (apply length_pos_of_ne_nil_xax <;> assumption)
-- @end

-- @problem gt_getLast_dropLast_L8
-- @category grind-tests-list
-- @uses gtpre_getLast_dropLast_L8
-- @lemmas List.getElem?_eq_none, List.getElem?_reverse, getLast?_eq_getElem?, List.head?_eq_getLast?_reverse, getElem?_dropLast, List.getLast?_reverse, List.length_dropLast, List.length_reverse, length_nil, List.reverse_reverse, head?_nil, getLast?_nil, List.head?_reverse, List.getLast?_eq_head?_reverse, List.getElem?_nil, reverse_nil, Or
-- @note grind tests v4.37.0-rc1 tests/elab/grind_getLast_dropLast.lean:8 (grind only)
{xs : List α} :
    xs.dropLast.getLast? = if xs.length ≤ 1 then none else xs[xs.length - 2]?
-- @end

-- @preamble gtpre_ground_pat_issue_L42
section Mathlib.Order.Defs.LinearOrder

class LinearOrder (α : Type) extends Max α where


end Mathlib.Order.Defs.LinearOrder

section Mathlib.Data.Int.Order.Basic

instance instLinearOrder : LinearOrder Int where


end Mathlib.Data.Int.Order.Basic

section Mathlib.Order.Lattice

variable {α : Type}


class SemilatticeSup (α : Type) where
  sup : α → α → α


instance SemilatticeSup.toMax [SemilatticeSup α] : Max α where max a b := SemilatticeSup.sup a b


instance LinearOrder.toSemilatticeSup {α : Type} [LinearOrder α] : SemilatticeSup α where
  sup := max


end Mathlib.Order.Lattice


section Mathlib.Algebra.Order.Group.Unbundled.Abs

variable {α : Type} [SemilatticeSup α] [Neg α] {a b : α}


@[grind]
def abs (a : α) : α := max a (-a)


end Mathlib.Algebra.Order.Group.Unbundled.Abs


axiom max_def_xax [Max α] [LE α] [DecidableLE α] (a b : α)
    : max a b = if a ≤ b then b else a
@[grind =] theorem max_def [Max α] [LE α] [DecidableLE α] (a b : α)
    : max a b = if a ≤ b then b else a := by
  first | exact max_def_xax (a := a) (b := b) | exact max_def_xax | (apply max_def_xax <;> assumption)
-- @end

-- @problem gt_ground_pat_issue_L42
-- @category grind-tests-defs
-- @uses gtpre_ground_pat_issue_L42
-- @lemmas abs, max_def
-- @note grind tests v4.37.0-rc1 tests/elab/grind_ground_pat_issue.lean:42
{a : Int} : abs a < 1 ↔ a = 0
-- @end

-- @preamble gtpre_ground_thm_L4
opaque π : Rat

axiom pi_pos : 0 < π
-- @end

-- @problem gt_ground_thm_L4
-- @category grind-tests-defs
-- @uses gtpre_ground_thm_L4
-- @lemmas pi_pos
-- @note grind tests v4.37.0-rc1 tests/elab/grind_ground_thm.lean:4
: 0 < 2 * π
-- @end

-- @preamble gtpre_guide_L16
section -- TODO: remove after we fix congr_eq
-- @end

-- @problem gt_guide_L16
-- @category grind-tests-defs
-- @uses gtpre_guide_L16
-- @note grind tests v4.37.0-rc1 tests/elab/grind_guide.lean:16
(a b c : α) (f : α → α) : f a = c → a = b → c = f b
-- @end

-- @preamble gtpre_guide_L266
section -- TODO: remove after we fix congr_eq

opaque f : Nat → Nat

opaque g : Nat → Nat

axiom fg_xax : f (g x) = x
@[grind =] theorem fg : f (g x) = x := by
  first | exact fg_xax  | exact fg_xax | (apply fg_xax <;> assumption)

opaque R : Nat → Nat → Prop

axiom Rtrans_xax : R x y → R y z → R x z
@[grind →] theorem Rtrans : R x y → R y z → R x z := by
  first | exact Rtrans_xax  | exact Rtrans_xax | (apply Rtrans_xax <;> assumption)

axiom Rsymm_xax : R x y → R y x
@[grind →] theorem Rsymm : R x y → R y x := by
  first | exact Rsymm_xax  | exact Rsymm_xax | (apply Rsymm_xax <;> assumption)

opaque bla : Nat → Nat

axiom blaThm_xax : bla (bla x) = bla x
theorem blaThm : bla (bla x) = bla x := by
  first | exact blaThm_xax  | exact blaThm_xax | (apply blaThm_xax <;> assumption)

grind_pattern blaThm => bla (bla x)


opaque U : Type

axiom mul : U → U → U

axiom one : U

axiom inv : U → U


axiom inv_of_mul_xax : mul a b = one → inv a = b
@[grind ←=] theorem inv_of_mul : mul a b = one → inv a = b := by
  first | exact inv_of_mul_xax  | exact inv_of_mul_xax | (apply inv_of_mul_xax <;> assumption)

abbrev Variable := String

def State := Variable → Nat

inductive Stmt : Type where
  | skip : Stmt
  | assign : Variable → (State → Nat) → Stmt
  | seq : Stmt → Stmt → Stmt
  | ifThenElse : (State → Prop) → Stmt → Stmt → Stmt
  | whileDo : (State → Prop) → Stmt → Stmt

infix:60 ";; " => Stmt.seq

export Stmt (skip assign seq ifThenElse whileDo)

set_option quotPrecheck false in
notation s:70 "[" x:70 "↦" n:70 "]" => (fun v ↦ if v = x then n else s v)

inductive BigStep : Stmt → State → State → Prop where
  | skip (s : State) : BigStep skip s s
  | assign (x : Variable) (a : State → Nat) (s : State) : BigStep (assign x a) s (s[x ↦ a s])
  | seq {S T : Stmt} {s t u : State} (hS : BigStep S s t) (hT : BigStep T t u) :
    BigStep (S;; T) s u
  | ite_true {B : State → Prop} {s t : State} (hcond : B s) (S T : Stmt) (hbody : BigStep S s t) :
    BigStep (ifThenElse B S T) s t
  | ite_false {B : State → Prop} {s t : State} (hcond : ¬ B s) (S T : Stmt) (hbody : BigStep T s t) :
    BigStep (ifThenElse B S T) s t
  | while_true {B S s t u} (hcond : B s) (hbody : BigStep S s t) (hrest : BigStep (whileDo B S) t u) :
    BigStep (whileDo B S) s u
  | while_false {B S s} (hcond : ¬ B s) : BigStep (whileDo B S) s s

notation:55 "(" S:55 "," s:55 ")" " ==> " t:55 => BigStep S s t


axiom cases_if_of_true_xax {B S T s t} (hcond : B s) : (ifThenElse B S T, s) ==> t → (S, s) ==> t
theorem cases_if_of_true {B S T s t} (hcond : B s) : (ifThenElse B S T, s) ==> t → (S, s) ==> t := by
  first | exact cases_if_of_true_xax (hcond := hcond) | exact cases_if_of_true_xax | (apply cases_if_of_true_xax <;> assumption)

axiom cases_if_of_false_xax {B S T s t} (hcond : ¬ B s) : (ifThenElse B S T, s) ==> t → (T, s) ==> t
theorem cases_if_of_false {B S T s t} (hcond : ¬ B s) : (ifThenElse B S T, s) ==> t → (T, s) ==> t := by
  first | exact cases_if_of_false_xax (hcond := hcond) | exact cases_if_of_false_xax | (apply cases_if_of_false_xax <;> assumption)

axiom if_iff_xax {B S T s t} : (ifThenElse B S T, s) ==> t ↔ (B s ∧ (S, s) ==> t) ∨ (¬ B s ∧ (T, s) ==> t)
theorem if_iff {B S T s t} : (ifThenElse B S T, s) ==> t ↔ (B s ∧ (S, s) ==> t) ∨ (¬ B s ∧ (T, s) ==> t) := by
  first | exact if_iff_xax  | exact if_iff_xax | (apply if_iff_xax <;> assumption)

attribute [grind =] Array.size_set Array.getElem_set_self Array.getElem_set_ne


namespace Ex

def f : List Nat → List Nat → Nat
  | _, 1 :: _ :: _ => 1
  | _, a :: _ => if a > 1 then 2 else 3
  | _, _  => 0


end Ex


inductive Vec (α : Type u) : Nat → Type u
  | nil : Vec α 0
  | cons : α → Vec α n → Vec α (n+1)


def h (v w : Vec α n) : Nat :=
  match v, w with
  | _, .cons _ (.cons _ _) => 20
  | .nil, _  => 30
  | _, _    => 40
-- @end

-- @problem gt_guide_L266
-- @category grind-tests-defs
-- @uses gtpre_guide_L266
-- @lemmas h.eq_def, fg, Rtrans, Rsymm, blaThm, inv_of_mul, Array.size_set, Array.getElem_set_self, Array.getElem_set_ne
-- @note grind tests v4.37.0-rc1 tests/elab/grind_guide.lean:266
: b = .cons 1 .nil → h a b = 40
-- @end

-- @preamble gtpre_inj2_L39
reset_grind_attrs%

set_option warn.sorry false

def succ (x : Nat) := x+1


axiom succ_inj_xax : Function.Injective succ
@[grind inj] theorem succ_inj : Function.Injective succ := by
  first | exact succ_inj_xax  | exact succ_inj_xax | (apply succ_inj_xax <;> assumption)

def double (x : Nat) := 2*x


axiom double_inj_xax : Function.Injective double
@[grind inj] theorem double_inj : Function.Injective double := by
  first | exact double_inj_xax  | exact double_inj_xax | (apply double_inj_xax <;> assumption)

axiom mul_2_inj_xax : Function.Injective (2 * ·)
@[grind inj] theorem mul_2_inj : Function.Injective (2 * ·) := by
  first | exact mul_2_inj_xax  | exact mul_2_inj_xax | (apply mul_2_inj_xax <;> assumption)

def Array.IsId (as : Array Nat) : Prop :=
  ∀ i : Fin as.size, as[i] = i


axiom array_inj_xax {as : Array Nat} (h : as.IsId) : Function.Injective (as[·]? : Fin as.size → Option Nat)
@[grind inj] theorem array_inj {as : Array Nat} (h : as.IsId) : Function.Injective (as[·]? : Fin as.size → Option Nat) := by
  first | exact array_inj_xax (as := as) (h := h) | exact array_inj_xax | (apply array_inj_xax <;> assumption)

structure InjFn (α : Type) (β : Type) where
  f : α → β
  h : Function.Injective f


instance : CoeFun (InjFn α β) (fun _ => α → β) where
  coe s := s.f


axiom fn_inj_xax (F : InjFn α β) : Function.Injective (F : α → β)
@[grind inj] theorem fn_inj (F : InjFn α β) : Function.Injective (F : α → β) := by
  first | exact fn_inj_xax (F := F) | exact fn_inj_xax | (apply fn_inj_xax <;> assumption)

def toList (a : α) : List α := [a]


axiom toList_inj_xax : Function.Injective (toList : α → List α)
@[grind inj] theorem toList_inj : Function.Injective (toList : α → List α) := by
  first | exact toList_inj_xax  | exact toList_inj_xax | (apply toList_inj_xax <;> assumption)
-- @end

-- @problem gt_inj2_L39
-- @category grind-tests-defs
-- @uses gtpre_inj2_L39
-- @lemmas succ_inj, double_inj, mul_2_inj, array_inj, fn_inj, toList_inj
-- @note grind tests v4.37.0-rc1 tests/elab/grind_inj2.lean:39
(x y : Nat) : succ (double x) = succ (double y) → x = y
-- @end

-- @preamble gtpre_inj2_L63
reset_grind_attrs%

set_option warn.sorry false

def succ (x : Nat) := x+1


axiom succ_inj_xax : Function.Injective succ
@[grind inj] theorem succ_inj : Function.Injective succ := by
  first | exact succ_inj_xax  | exact succ_inj_xax | (apply succ_inj_xax <;> assumption)

def double (x : Nat) := 2*x


axiom double_inj_xax : Function.Injective double
@[grind inj] theorem double_inj : Function.Injective double := by
  first | exact double_inj_xax  | exact double_inj_xax | (apply double_inj_xax <;> assumption)

axiom mul_2_inj_xax : Function.Injective (2 * ·)
@[grind inj] theorem mul_2_inj : Function.Injective (2 * ·) := by
  first | exact mul_2_inj_xax  | exact mul_2_inj_xax | (apply mul_2_inj_xax <;> assumption)

def Array.IsId (as : Array Nat) : Prop :=
  ∀ i : Fin as.size, as[i] = i


axiom array_inj_xax {as : Array Nat} (h : as.IsId) : Function.Injective (as[·]? : Fin as.size → Option Nat)
@[grind inj] theorem array_inj {as : Array Nat} (h : as.IsId) : Function.Injective (as[·]? : Fin as.size → Option Nat) := by
  first | exact array_inj_xax (as := as) (h := h) | exact array_inj_xax | (apply array_inj_xax <;> assumption)

structure InjFn (α : Type) (β : Type) where
  f : α → β
  h : Function.Injective f


instance : CoeFun (InjFn α β) (fun _ => α → β) where
  coe s := s.f


axiom fn_inj_xax (F : InjFn α β) : Function.Injective (F : α → β)
@[grind inj] theorem fn_inj (F : InjFn α β) : Function.Injective (F : α → β) := by
  first | exact fn_inj_xax (F := F) | exact fn_inj_xax | (apply fn_inj_xax <;> assumption)

def toList (a : α) : List α := [a]


axiom toList_inj_xax : Function.Injective (toList : α → List α)
@[grind inj] theorem toList_inj : Function.Injective (toList : α → List α) := by
  first | exact toList_inj_xax  | exact toList_inj_xax | (apply toList_inj_xax <;> assumption)

opaque p : Nat → Nat → Prop

axiom peq_xax : p x y = (x = double (succ y))
@[grind =] theorem peq : p x y = (x = double (succ y)) := by
  first | exact peq_xax  | exact peq_xax | (apply peq_xax <;> assumption)
-- @end

-- @problem gt_inj2_L63
-- @category grind-tests-defs
-- @uses gtpre_inj2_L63
-- @lemmas succ_inj, double_inj, mul_2_inj, array_inj, fn_inj, toList_inj, peq
-- @note grind tests v4.37.0-rc1 tests/elab/grind_inj2.lean:63
(x y : Nat) : (double (succ x)) = a → p a y → x = y
-- @end

-- @preamble gtpre_intro_simp_target_L43
def Imp (a b : Prop) : Prop := a → b

axiom Imp_eq_xax (a b : Prop) : Imp a b = (a → b)
@[grind norm] theorem Imp_eq (a b : Prop) : Imp a b = (a → b) := by
  first | exact Imp_eq_xax (a := a) (b := b) | exact Imp_eq_xax | (apply Imp_eq_xax <;> assumption)

def All (p : Nat → Prop) : Prop := ∀ x, p x

axiom All_eq_xax (p : Nat → Prop) : All p = ∀ x, p x
@[grind norm] theorem All_eq (p : Nat → Prop) : All p = ∀ x, p x := by
  first | exact All_eq_xax (p := p) | exact All_eq_xax | (apply All_eq_xax <;> assumption)
-- @end

-- @problem gt_intro_simp_target_L43
-- @category grind-tests-defs
-- @uses gtpre_intro_simp_target_L43
-- @lemmas Imp_eq, All_eq
-- @note grind tests v4.37.0-rc1 tests/elab/grind_intro_simp_target.lean:43
(a b : Nat) (h : a < b) : a ≤ b
-- @end

-- @problem gt_issue_16228_L10
-- @category grind-tests-arith
-- @note grind tests v4.37.0-rc1 tests/elab/grind_issue_16228.lean:10
(x : Int) : x % 3 ≤ 2 * x % 3 → 4 * x % 3 ≤ 2 * x % 3
-- @end

-- @problem gt_ite_congr_L2
-- @category grind-tests-euf
-- @note grind tests v4.37.0-rc1 tests/elab/grind_ite_congr.lean:2
: ((if true then id else id) false) = false
-- @end

-- @problem gt_ite_split_issue_L26
-- @category grind-tests-euf
-- @note grind tests v4.37.0-rc1 tests/elab/grind_ite_split_issue.lean:26
(a : Int) : max a a = a
-- @end

-- @problem gt_linearize_L35
-- @category grind-tests-arith
-- @note grind tests v4.37.0-rc1 tests/elab/grind_linearize.lean:35
(h : s = 4) : 4 < s - 1 + (s - 1) * (s - 1 - 1) / 2
-- @end

-- @problem gt_linearize_L65
-- @category grind-tests-arith
-- @note grind tests v4.37.0-rc1 tests/elab/grind_linearize.lean:65
(a b c d : Nat) : b > 1 → d = 1 → b ≤ d + 1 → a % b = 1 → a = 2 * c → False
-- @end

-- @problem gt_linearize_L95
-- @category grind-tests-arith
-- @note grind tests v4.37.0-rc1 tests/elab/grind_linearize.lean:95
(b : Nat) : 4 / b = 1 → b ≤ 2 → 2 ≤ b → False
-- @end

-- @preamble gtpre_list_L6
reset_grind_attrs%

namespace List


attribute [local grind =] List.length_cons in
-- @end

-- @problem gt_list_L6
-- @category grind-tests-list
-- @uses gtpre_list_L6
-- @lemmas List.length_cons
-- @note grind tests v4.37.0-rc1 tests/elab/grind_list.lean:6
: 0 < (x :: t).length
-- @end

-- @preamble gtpre_list_L45
reset_grind_attrs%

namespace List


attribute [local grind =] List.length_cons in

attribute [local grind =] getElem?_eq_getElem in

attribute [local grind =] length_replicate in

attribute [local grind =] getElem_replicate in

attribute [local grind =] getElem?_eq_none in

axiom getElem?_replicate'_xax : (replicate n a)[m]? = if m < n then some a else none
theorem getElem?_replicate' : (replicate n a)[m]? = if m < n then some a else none := by
  first | exact getElem?_replicate'_xax  | exact getElem?_replicate'_xax | (apply getElem?_replicate'_xax <;> assumption)

attribute [local grind =] getElem?_eq_some_iff in

attribute [local grind =] getElem!_pos in

axiom getElem!_of_getElem?'_xax [Inhabited α] :
    ∀ {l : List α} {i : Nat}, l[i]? = some b → l[i]! = b
theorem getElem!_of_getElem?' [Inhabited α] :
    ∀ {l : List α} {i : Nat}, l[i]? = some b → l[i]! = b := by
  first | exact getElem!_of_getElem?'_xax  | exact getElem!_of_getElem?'_xax | (apply getElem!_of_getElem?'_xax <;> assumption)

attribute [local grind =] Option.map_some Option.map_none in

attribute [local grind =] getElem?_map in

attribute [local grind =] getElem?_replicate in

axiom map_replicate'_xax : (replicate n a).map f = replicate n (f a)
theorem map_replicate' : (replicate n a).map f = replicate n (f a) := by
  first | exact map_replicate'_xax  | exact map_replicate'_xax | (apply map_replicate'_xax <;> assumption)

attribute [grind ext] List.ext_getElem?


attribute [local grind =] Option.map_some Option.map_none in

attribute [local grind =] getElem?_map in

attribute [local grind =] getElem?_replicate in

axiom map_replicate''_xax : (replicate n a).map f = replicate n (f a)
theorem map_replicate'' : (replicate n a).map f = replicate n (f a) := by
  first | exact map_replicate''_xax  | exact map_replicate''_xax | (apply map_replicate''_xax <;> assumption)

attribute [local grind =] getLast?_eq_some_iff in

attribute [local grind] mem_concat_self in

axiom mem_of_getLast?_eq_some'_xax {xs : List α} {a : α} (h : xs.getLast? = some a) : a ∈ xs
theorem mem_of_getLast?_eq_some' {xs : List α} {a : α} (h : xs.getLast? = some a) : a ∈ xs := by
  first | exact mem_of_getLast?_eq_some'_xax (xs := xs) (a := a) (h := h) | exact mem_of_getLast?_eq_some'_xax | (apply mem_of_getLast?_eq_some'_xax <;> assumption)

attribute [local grind =] getElem_cons_zero in

attribute [local grind =] getElem?_cons_zero in
-- @end

-- @problem gt_list_L45
-- @category grind-tests-list
-- @uses gtpre_list_L45
-- @lemmas List.length_cons, getElem?_eq_getElem, length_replicate, getElem_replicate, getElem?_eq_none, getElem?_eq_some_iff, getElem!_pos, Option.map_some, Option.map_none, getElem?_map, getElem?_replicate, getLast?_eq_some_iff, mem_concat_self, getElem_cons_zero, getElem?_cons_zero
-- @note grind tests v4.37.0-rc1 tests/elab/grind_list.lean:45
(h : (a :: t)[0]? = some b) : (a :: t)[0] = b
-- @end

-- @preamble gtpre_list3_L19
open List Nat


namespace Hidden



axiom getElem?_eq_some_iff_xax {l : List α} : l[i]? = some a ↔ ∃ h : i < l.length, l[i] = a
theorem getElem?_eq_some_iff {l : List α} : l[i]? = some a ↔ ∃ h : i < l.length, l[i] = a := by
  first | exact getElem?_eq_some_iff_xax (l := l) | exact getElem?_eq_some_iff_xax | (apply getElem?_eq_some_iff_xax <;> assumption)
-- @end

-- @problem gt_list3_L19
-- @category grind-tests-list
-- @uses gtpre_list3_L19
-- @note grind tests v4.37.0-rc1 tests/elab/grind_list3.lean:19
{l : List α} : some a = l[i]? ↔ ∃ h : i < l.length, l[i] = a
-- @end

-- @preamble gtpre_list3_L270
open List Nat


namespace Hidden



axiom getElem?_eq_some_iff_xax {l : List α} : l[i]? = some a ↔ ∃ h : i < l.length, l[i] = a
theorem getElem?_eq_some_iff {l : List α} : l[i]? = some a ↔ ∃ h : i < l.length, l[i] = a := by
  first | exact getElem?_eq_some_iff_xax (l := l) | exact getElem?_eq_some_iff_xax | (apply getElem?_eq_some_iff_xax <;> assumption)

axiom some_eq_getElem?_iff_xax {l : List α} : some a = l[i]? ↔ ∃ h : i < l.length, l[i] = a
theorem some_eq_getElem?_iff {l : List α} : some a = l[i]? ↔ ∃ h : i < l.length, l[i] = a := by
  first | exact some_eq_getElem?_iff_xax (l := l) | exact some_eq_getElem?_iff_xax | (apply some_eq_getElem?_iff_xax <;> assumption)

axiom some_getElem_eq_getElem?_iff_xax {xs : List α} {i : Nat} (h : i < xs.length) :
    (some xs[i] = xs[i]?) ↔ True
theorem some_getElem_eq_getElem?_iff {xs : List α} {i : Nat} (h : i < xs.length) :
    (some xs[i] = xs[i]?) ↔ True := by
  first | exact some_getElem_eq_getElem?_iff_xax (xs := xs) (i := i) (h := h) | exact some_getElem_eq_getElem?_iff_xax | (apply some_getElem_eq_getElem?_iff_xax <;> assumption)

axiom getElem?_eq_some_getElem_iff_xax {xs : List α} {i : Nat} (h : i < xs.length) :
    (xs[i]? = some xs[i]) ↔ True
theorem getElem?_eq_some_getElem_iff {xs : List α} {i : Nat} (h : i < xs.length) :
    (xs[i]? = some xs[i]) ↔ True := by
  first | exact getElem?_eq_some_getElem_iff_xax (xs := xs) (i := i) (h := h) | exact getElem?_eq_some_getElem_iff_xax | (apply getElem?_eq_some_getElem_iff_xax <;> assumption)

axiom getElem_eq_iff_xax {l : List α} {i : Nat} (h : i < l.length) : l[i] = x ↔ l[i]? = some x
theorem getElem_eq_iff {l : List α} {i : Nat} (h : i < l.length) : l[i] = x ↔ l[i]? = some x := by
  first | exact getElem_eq_iff_xax (l := l) (i := i) (h := h) | exact getElem_eq_iff_xax | (apply getElem_eq_iff_xax <;> assumption)

axiom getElem_eq_getElem?_get_xax {l : List α} {i : Nat} (h : i < l.length) :
    l[i] = l[i]?.get (by simp [h])
theorem getElem_eq_getElem?_get {l : List α} {i : Nat} (h : i < l.length) :
    l[i] = l[i]?.get (by simp [h]) := by
  first | exact getElem_eq_getElem?_get_xax (l := l) (i := i) (h := h) | exact getElem_eq_getElem?_get_xax | (apply getElem_eq_getElem?_get_xax <;> assumption)

axiom getD_getElem?_xax {l : List α} {i : Nat} {d : α} :
    l[i]?.getD d = if p : i < l.length then l[i]'p else d
theorem getD_getElem? {l : List α} {i : Nat} {d : α} :
    l[i]?.getD d = if p : i < l.length then l[i]'p else d := by
  first | exact getD_getElem?_xax (l := l) (i := i) (d := d) | exact getD_getElem?_xax | (apply getD_getElem?_xax <;> assumption)

axiom getElem_singleton_xax {a : α} {i : Nat} (h : i < 1) : [a][i] = a
theorem getElem_singleton {a : α} {i : Nat} (h : i < 1) : [a][i] = a := by
  first | exact getElem_singleton_xax (a := a) (i := i) (h := h) | exact getElem_singleton_xax | (apply getElem_singleton_xax <;> assumption)

axiom getElem?_singleton_xax {a : α} {i : Nat} : [a][i]? = if i = 0 then some a else none
theorem getElem?_singleton {a : α} {i : Nat} : [a][i]? = if i = 0 then some a else none := by
  first | exact getElem?_singleton_xax (a := a) (i := i) | exact getElem?_singleton_xax | (apply getElem?_singleton_xax <;> assumption)

axiom getElem_zero_xax {l : List α} (h : 0 < l.length) : l[0] = l.head (length_pos_iff.mp h)
theorem getElem_zero {l : List α} (h : 0 < l.length) : l[0] = l.head (length_pos_iff.mp h) := by
  first | exact getElem_zero_xax (l := l) (h := h) | exact getElem_zero_xax | (apply getElem_zero_xax <;> assumption)

axiom ext_getElem_xax {l₁ l₂ : List α} (hl : length l₁ = length l₂)
    (h : ∀ (i : Nat) (h₁ : i < l₁.length) (h₂ : i < l₂.length), l₁[i]'h₁ = l₂[i]'h₂) : l₁ = l₂
theorem ext_getElem {l₁ l₂ : List α} (hl : length l₁ = length l₂)
    (h : ∀ (i : Nat) (h₁ : i < l₁.length) (h₂ : i < l₂.length), l₁[i]'h₁ = l₂[i]'h₂) : l₁ = l₂ := by
  first | exact ext_getElem_xax (l₁ := l₁) (l₂ := l₂) (hl := hl) (h := h) | exact ext_getElem_xax | (apply ext_getElem_xax <;> assumption)

axiom getElem_concat_length_xax {l : List α} {a : α} {i : Nat} (h : i = l.length) (w) :
    (l ++ [a])[i]'w = a
theorem getElem_concat_length {l : List α} {a : α} {i : Nat} (h : i = l.length) (w) :
    (l ++ [a])[i]'w = a := by
  first | exact getElem_concat_length_xax (l := l) (a := a) (i := i) (h := h) | exact getElem_concat_length_xax | (apply getElem_concat_length_xax <;> assumption)

axiom exists_mem_cons_xax {p : α → Prop} {a : α} {l : List α} :
    (∃ x, ∃ _ : x ∈ a :: l, p x) ↔ p a ∨ ∃ x, ∃ _ : x ∈ l, p x
theorem exists_mem_cons {p : α → Prop} {a : α} {l : List α} :
    (∃ x, ∃ _ : x ∈ a :: l, p x) ↔ p a ∨ ∃ x, ∃ _ : x ∈ l, p x := by
  first | exact exists_mem_cons_xax (p := p) (a := a) (l := l) | exact exists_mem_cons_xax | (apply exists_mem_cons_xax <;> assumption)

axiom getElem?_of_mem_xax {a} {l : List α} (h : a ∈ l) : ∃ i : Nat, l[i]? = some a
theorem getElem?_of_mem {a} {l : List α} (h : a ∈ l) : ∃ i : Nat, l[i]? = some a := by
  first | exact getElem?_of_mem_xax (l := l) (h := h) | exact getElem?_of_mem_xax | (apply getElem?_of_mem_xax <;> assumption)

axiom any_eq_xax {l : List α} : l.any p = decide (∃ x, x ∈ l ∧ p x)
theorem any_eq {l : List α} : l.any p = decide (∃ x, x ∈ l ∧ p x) := by
  first | exact any_eq_xax (l := l) | exact any_eq_xax | (apply any_eq_xax <;> assumption)

axiom all_eq_xax {l : List α} : l.all p = decide (∀ x, x ∈ l → p x)
theorem all_eq {l : List α} : l.all p = decide (∀ x, x ∈ l → p x) := by
  first | exact all_eq_xax (l := l) | exact all_eq_xax | (apply all_eq_xax <;> assumption)

axiom decide_exists_mem_xax {l : List α} {p : α → Prop} [DecidablePred p] :
    decide (∃ x, x ∈ l ∧ p x) = l.any p
theorem decide_exists_mem {l : List α} {p : α → Prop} [DecidablePred p] :
    decide (∃ x, x ∈ l ∧ p x) = l.any p := by
  first | exact decide_exists_mem_xax (l := l) (p := p) | exact decide_exists_mem_xax | (apply decide_exists_mem_xax <;> assumption)

axiom decide_forall_mem_xax {l : List α} {p : α → Prop} [DecidablePred p] :
    decide (∀ x, x ∈ l → p x) = l.all p
theorem decide_forall_mem {l : List α} {p : α → Prop} [DecidablePred p] :
    decide (∀ x, x ∈ l → p x) = l.all p := by
  first | exact decide_forall_mem_xax (l := l) (p := p) | exact decide_forall_mem_xax | (apply decide_forall_mem_xax <;> assumption)

axiom any_eq_true_xax {l : List α} : l.any p = true ↔ ∃ x, x ∈ l ∧ p x
theorem any_eq_true {l : List α} : l.any p = true ↔ ∃ x, x ∈ l ∧ p x := by
  first | exact any_eq_true_xax (l := l) | exact any_eq_true_xax | (apply any_eq_true_xax <;> assumption)

axiom all_eq_true_xax {l : List α} : l.all p = true ↔ ∀ x, x ∈ l → p x
theorem all_eq_true {l : List α} : l.all p = true ↔ ∀ x, x ∈ l → p x := by
  first | exact all_eq_true_xax (l := l) | exact all_eq_true_xax | (apply all_eq_true_xax <;> assumption)

axiom any_eq_false_xax {l : List α} : l.any p = false ↔ ∀ x, x ∈ l → ¬p x
theorem any_eq_false {l : List α} : l.any p = false ↔ ∀ x, x ∈ l → ¬p x := by
  first | exact any_eq_false_xax (l := l) | exact any_eq_false_xax | (apply any_eq_false_xax <;> assumption)

axiom all_eq_false_xax {l : List α} : l.all p = false ↔ ∃ x, x ∈ l ∧ ¬p x
theorem all_eq_false {l : List α} : l.all p = false ↔ ∃ x, x ∈ l ∧ ¬p x := by
  first | exact all_eq_false_xax (l := l) | exact all_eq_false_xax | (apply all_eq_false_xax <;> assumption)

axiom all_bne_xax [BEq α] {l : List α} : (l.all fun x => a != x) = !l.contains a
theorem all_bne [BEq α] {l : List α} : (l.all fun x => a != x) = !l.contains a := by
  first | exact all_bne_xax (l := l) | exact all_bne_xax | (apply all_bne_xax <;> assumption)

axiom getElem?_set_self'_xax {l : List α} {i : Nat} {a : α} :
    (set l i a)[i]? = Function.const _ a <$> l[i]?
theorem getElem?_set_self' {l : List α} {i : Nat} {a : α} :
    (set l i a)[i]? = Function.const _ a <$> l[i]? := by
  first | exact getElem?_set_self'_xax (l := l) (i := i) (a := a) | exact getElem?_set_self'_xax | (apply getElem?_set_self'_xax <;> assumption)

axiom getElem?_set'_xax {l : List α} {i j : Nat} {a : α} :
    (set l i a)[j]? = if i = j then Function.const _ a <$> l[j]? else l[j]?
theorem getElem?_set' {l : List α} {i j : Nat} {a : α} :
    (set l i a)[j]? = if i = j then Function.const _ a <$> l[j]? else l[j]? := by
  first | exact getElem?_set'_xax (l := l) (i := i) (j := j) (a := a) | exact getElem?_set'_xax | (apply getElem?_set'_xax <;> assumption)

axiom _root_.List.length_pos_of_ne_nil_xax {l : List α} (h : l ≠ []) : 0 < l.length
theorem _root_.List.length_pos_of_ne_nil {l : List α} (h : l ≠ []) : 0 < l.length := by
  first | exact _root_.List.length_pos_of_ne_nil_xax (l := l) (h := h) | exact _root_.List.length_pos_of_ne_nil_xax | (apply _root_.List.length_pos_of_ne_nil_xax <;> assumption)

axiom getLast_eq_getLastD_xax {a l} (h) : @getLast α (a::l) h = getLastD l a
theorem getLast_eq_getLastD {a l} (h) : @getLast α (a::l) h = getLastD l a := by
  first | exact getLast_eq_getLastD_xax  | exact getLast_eq_getLastD_xax | (apply getLast_eq_getLastD_xax <;> assumption)

axiom getLast!_cons_eq_getLastD_xax [Inhabited α] : @getLast! α _ (a::l) = getLastD l a
theorem getLast!_cons_eq_getLastD [Inhabited α] : @getLast! α _ (a::l) = getLastD l a := by
  first | exact getLast!_cons_eq_getLastD_xax  | exact getLast!_cons_eq_getLastD_xax | (apply getLast!_cons_eq_getLastD_xax <;> assumption)

axiom getElem_cons_length_xax {x : α} {xs : List α} {i : Nat} (h : i = xs.length) :
    (x :: xs)[i]'(by simp [h]) = (x :: xs).getLast (cons_ne_nil x xs)
theorem getElem_cons_length {x : α} {xs : List α} {i : Nat} (h : i = xs.length) :
    (x :: xs)[i]'(by simp [h]) = (x :: xs).getLast (cons_ne_nil x xs) := by
  first | exact getElem_cons_length_xax (x := x) (xs := xs) (i := i) (h := h) | exact getElem_cons_length_xax | (apply getElem_cons_length_xax <;> assumption)

axiom getLast_eq_iff_getLast?_eq_some_xax {xs : List α} (h) :
    xs.getLast h = a ↔ xs.getLast? = some a
theorem getLast_eq_iff_getLast?_eq_some {xs : List α} (h) :
    xs.getLast h = a ↔ xs.getLast? = some a := by
  first | exact getLast_eq_iff_getLast?_eq_some_xax (xs := xs) | exact getLast_eq_iff_getLast?_eq_some_xax | (apply getLast_eq_iff_getLast?_eq_some_xax <;> assumption)

axiom getLast!_nil_xax [Inhabited α] : ([] : List α).getLast! = default
theorem getLast!_nil [Inhabited α] : ([] : List α).getLast! = default := by
  first | exact getLast!_nil_xax  | exact getLast!_nil_xax | (apply getLast!_nil_xax <;> assumption)

axiom getLast!_eq_getLast?_getD_xax [Inhabited α] {l : List α} : getLast! l = (getLast? l).getD default
theorem getLast!_eq_getLast?_getD [Inhabited α] {l : List α} : getLast! l = (getLast? l).getD default := by
  first | exact getLast!_eq_getLast?_getD_xax (l := l) | exact getLast!_eq_getLast?_getD_xax | (apply getLast!_eq_getLast?_getD_xax <;> assumption)

axiom getLast!_eq_getElem!_xax [Inhabited α] {l : List α} : l.getLast! = l[l.length - 1]!
theorem getLast!_eq_getElem! [Inhabited α] {l : List α} : l.getLast! = l[l.length - 1]! := by
  first | exact getLast!_eq_getElem!_xax (l := l) | exact getLast!_eq_getElem!_xax | (apply getLast!_eq_getElem!_xax <;> assumption)

axiom mem_map_xax {f : α → β} {l : List α} : b ∈ l.map f ↔ ∃ a, a ∈ l ∧ f a = b
theorem mem_map {f : α → β} {l : List α} : b ∈ l.map f ↔ ∃ a, a ∈ l ∧ f a = b := by
  first | exact mem_map_xax (f := f) (l := l) | exact mem_map_xax | (apply mem_map_xax <;> assumption)

axiom forall_mem_map_xax {f : α → β} {l : List α} {P : β → Prop} :
    (∀ (i) (_ : i ∈ l.map f), P i) ↔ ∀ (j) (_ : j ∈ l), P (f j)
theorem forall_mem_map {f : α → β} {l : List α} {P : β → Prop} :
    (∀ (i) (_ : i ∈ l.map f), P i) ↔ ∀ (j) (_ : j ∈ l), P (f j) := by
  first | exact forall_mem_map_xax (f := f) (l := l) (P := P) | exact forall_mem_map_xax | (apply forall_mem_map_xax <;> assumption)

axiom map_inj_right_xax {f : α → β} (w : ∀ x y, f x = f y → x = y) : map f l = map f l' ↔ l = l'
theorem map_inj_right {f : α → β} (w : ∀ x y, f x = f y → x = y) : map f l = map f l' ↔ l = l' := by
  first | exact map_inj_right_xax (f := f) (w := w) | exact map_inj_right_xax | (apply map_inj_right_xax <;> assumption)

axiom map_eq_cons_iff_xax {f : α → β} {l : List α} :
    map f l = b :: l₂ ↔ ∃ a l₁, l = a :: l₁ ∧ f a = b ∧ map f l₁ = l₂
theorem map_eq_cons_iff {f : α → β} {l : List α} :
    map f l = b :: l₂ ↔ ∃ a l₁, l = a :: l₁ ∧ f a = b ∧ map f l₁ = l₂ := by
  first | exact map_eq_cons_iff_xax (f := f) (l := l) | exact map_eq_cons_iff_xax | (apply map_eq_cons_iff_xax <;> assumption)

axiom getLast_map_xax {f : α → β} {l : List α} (h) :
    getLast (map f l) h = f (getLast l (by simpa using h))
theorem getLast_map {f : α → β} {l : List α} (h) :
    getLast (map f l) h = f (getLast l (by simpa using h)) := by
  first | exact getLast_map_xax (f := f) (l := l) | exact getLast_map_xax | (apply getLast_map_xax <;> assumption)

axiom getLast?_map_xax {f : α → β} {l : List α} : (map f l).getLast? = l.getLast?.map f
theorem getLast?_map {f : α → β} {l : List α} : (map f l).getLast? = l.getLast?.map f := by
  first | exact getLast?_map_xax (f := f) (l := l) | exact getLast?_map_xax | (apply getLast?_map_xax <;> assumption)

axiom length_filter_eq_length_iff_xax {l} : (filter p l).length = l.length ↔ ∀ a ∈ l, p a
theorem length_filter_eq_length_iff {l} : (filter p l).length = l.length ↔ ∀ a ∈ l, p a := by
  first | exact length_filter_eq_length_iff_xax  | exact length_filter_eq_length_iff_xax | (apply length_filter_eq_length_iff_xax <;> assumption)

axiom filterMap_length_eq_length_xax {l} :
    (filterMap f l).length = l.length ↔ ∀ a ∈ l, (f a).isSome
theorem filterMap_length_eq_length {l} :
    (filterMap f l).length = l.length ↔ ∀ a ∈ l, (f a).isSome := by
  first | exact filterMap_length_eq_length_xax  | exact filterMap_length_eq_length_xax | (apply filterMap_length_eq_length_xax <;> assumption)

axiom filterMap_eq_filter_xax {p : α → Bool} :
    filterMap (Option.guard (p ·)) = filter p
theorem filterMap_eq_filter {p : α → Bool} :
    filterMap (Option.guard (p ·)) = filter p := by
  first | exact filterMap_eq_filter_xax (p := p) | exact filterMap_eq_filter_xax | (apply filterMap_eq_filter_xax <;> assumption)

axiom mem_filterMap_xax {f : α → Option β} {l : List α} {b : β} :
    b ∈ filterMap f l ↔ ∃ a, a ∈ l ∧ f a = some b
theorem mem_filterMap {f : α → Option β} {l : List α} {b : β} :
    b ∈ filterMap f l ↔ ∃ a, a ∈ l ∧ f a = some b := by
  first | exact mem_filterMap_xax (f := f) (l := l) (b := b) | exact mem_filterMap_xax | (apply mem_filterMap_xax <;> assumption)

axiom filterMap_eq_nil_iff_xax {l} : filterMap f l = [] ↔ ∀ a ∈ l, f a = none
theorem filterMap_eq_nil_iff {l} : filterMap f l = [] ↔ ∀ a ∈ l, f a = none := by
  first | exact filterMap_eq_nil_iff_xax  | exact filterMap_eq_nil_iff_xax | (apply filterMap_eq_nil_iff_xax <;> assumption)

axiom append_of_mem_xax {a : α} {l : List α} : a ∈ l → ∃ s t : List α, l = s ++ a :: t
theorem append_of_mem {a : α} {l : List α} : a ∈ l → ∃ s t : List α, l = s ++ a :: t := by
  first | exact append_of_mem_xax (a := a) (l := l) | exact append_of_mem_xax | (apply append_of_mem_xax <;> assumption)

axiom mem_iff_append_xax {a : α} {l : List α} : a ∈ l ↔ ∃ s t : List α, l = s ++ a :: t
theorem mem_iff_append {a : α} {l : List α} : a ∈ l ↔ ∃ s t : List α, l = s ++ a :: t := by
  first | exact mem_iff_append_xax (a := a) (l := l) | exact mem_iff_append_xax | (apply mem_iff_append_xax <;> assumption)

axiom forall_mem_append_xax {p : α → Prop} {l₁ l₂ : List α} :
    (∀ (x) (_ : x ∈ l₁ ++ l₂), p x) ↔ (∀ (x) (_ : x ∈ l₁), p x) ∧ (∀ (x) (_ : x ∈ l₂), p x)
theorem forall_mem_append {p : α → Prop} {l₁ l₂ : List α} :
    (∀ (x) (_ : x ∈ l₁ ++ l₂), p x) ↔ (∀ (x) (_ : x ∈ l₁), p x) ∧ (∀ (x) (_ : x ∈ l₂), p x) := by
  first | exact forall_mem_append_xax (p := p) (l₁ := l₁) (l₂ := l₂) | exact forall_mem_append_xax | (apply forall_mem_append_xax <;> assumption)

axiom getElem_append_right'_xax (l₁ : List α) {l₂ : List α} {i : Nat} (hi : i < l₂.length) :
    l₂[i] = (l₁ ++ l₂)[i + l₁.length]'(by grind)
theorem getElem_append_right' (l₁ : List α) {l₂ : List α} {i : Nat} (hi : i < l₂.length) :
    l₂[i] = (l₁ ++ l₂)[i + l₁.length]'(by grind) := by
  first | exact getElem_append_right'_xax (l₁ := l₁) (l₂ := l₂) (i := i) (hi := hi) | exact getElem_append_right'_xax | (apply getElem_append_right'_xax <;> assumption)

axiom getElem_of_append_xax {l : List α} (eq : l = l₁ ++ a :: l₂) (h : l₁.length = i) :
    l[i]'(by grind) = a
theorem getElem_of_append {l : List α} (eq : l = l₁ ++ a :: l₂) (h : l₁.length = i) :
    l[i]'(by grind) = a := by
  first | exact getElem_of_append_xax (l := l) (eq := eq) (h := h) | exact getElem_of_append_xax | (apply getElem_of_append_xax <;> assumption)

axiom append_eq_append_iff_xax {ws xs ys zs : List α} :
    ws ++ xs = ys ++ zs ↔ (∃ as, ys = ws ++ as ∧ xs = as ++ zs) ∨ ∃ bs, ws = ys ++ bs ∧ zs = bs ++ xs
theorem append_eq_append_iff {ws xs ys zs : List α} :
    ws ++ xs = ys ++ zs ↔ (∃ as, ys = ws ++ as ∧ xs = as ++ zs) ∨ ∃ bs, ws = ys ++ bs ∧ zs = bs ++ xs := by
  first | exact append_eq_append_iff_xax (ws := ws) (xs := xs) (ys := ys) (zs := zs) | exact append_eq_append_iff_xax | (apply append_eq_append_iff_xax <;> assumption)

axiom concat_append_xax {a : α} {l₁ l₂ : List α} : concat l₁ a ++ l₂ = l₁ ++ a :: l₂
theorem concat_append {a : α} {l₁ l₂ : List α} : concat l₁ a ++ l₂ = l₁ ++ a :: l₂ := by
  first | exact concat_append_xax (a := a) (l₁ := l₁) (l₂ := l₂) | exact concat_append_xax | (apply concat_append_xax <;> assumption)

axiom append_concat_xax {a : α} {l₁ l₂ : List α} : l₁ ++ concat l₂ a = concat (l₁ ++ l₂) a
theorem append_concat {a : α} {l₁ l₂ : List α} : l₁ ++ concat l₂ a = concat (l₁ ++ l₂) a := by
  first | exact append_concat_xax (a := a) (l₁ := l₁) (l₂ := l₂) | exact append_concat_xax | (apply append_concat_xax <;> assumption)

axiom map_concat_xax {f : α → β} {a : α} {l : List α} : map f (concat l a) = concat (map f l) (f a)
theorem map_concat {f : α → β} {a : α} {l : List α} : map f (concat l a) = concat (map f l) (f a) := by
  first | exact map_concat_xax (f := f) (a := a) (l := l) | exact map_concat_xax | (apply map_concat_xax <;> assumption)

axiom flatMap_map_xax (f : α → β) (g : β → List γ) (l : List α) :
    (map f l).flatMap g = l.flatMap (fun a => g (f a))
theorem flatMap_map (f : α → β) (g : β → List γ) (l : List α) :
    (map f l).flatMap g = l.flatMap (fun a => g (f a)) := by
  first | exact flatMap_map_xax (f := f) (g := g) (l := l) | exact flatMap_map_xax | (apply flatMap_map_xax <;> assumption)

axiom flatMap_eq_foldl_xax {f : α → List β} {l : List α} :
    l.flatMap f = l.foldl (fun acc a => acc ++ f a) []
theorem flatMap_eq_foldl {f : α → List β} {l : List α} :
    l.flatMap f = l.foldl (fun acc a => acc ++ f a) [] := by
  first | exact flatMap_eq_foldl_xax (f := f) (l := l) | exact flatMap_eq_foldl_xax | (apply flatMap_eq_foldl_xax <;> assumption)

axiom getElem?_replicate_xax : (replicate n a)[i]? = if i < n then some a else none
theorem getElem?_replicate : (replicate n a)[i]? = if i < n then some a else none := by
  first | exact getElem?_replicate_xax  | exact getElem?_replicate_xax | (apply getElem?_replicate_xax <;> assumption)

axiom filter_replicate_xax : (replicate n a).filter p = if p a then replicate n a else []
theorem filter_replicate : (replicate n a).filter p = if p a then replicate n a else [] := by
  first | exact filter_replicate_xax  | exact filter_replicate_xax | (apply filter_replicate_xax <;> assumption)

axiom filterMap_replicate_xax {f : α → Option β} :
    (replicate n a).filterMap f = match f a with | none => [] | .some b => replicate n b
theorem filterMap_replicate {f : α → Option β} :
    (replicate n a).filterMap f = match f a with | none => [] | .some b => replicate n b := by
  first | exact filterMap_replicate_xax (f := f) | exact filterMap_replicate_xax | (apply filterMap_replicate_xax <;> assumption)

axiom sum_replicate_nat_xax {n : Nat} {a : Nat} : (replicate n a).sum = n * a
theorem sum_replicate_nat {n : Nat} {a : Nat} : (replicate n a).sum = n * a := by
  first | exact sum_replicate_nat_xax (n := n) (a := a) | exact sum_replicate_nat_xax | (apply sum_replicate_nat_xax <;> assumption)

axiom getElem?_reverse'_xax : ∀ {l : List α} {i j}, i + j + 1 = length l →
    l.reverse[i]? = l[j]?
theorem getElem?_reverse' : ∀ {l : List α} {i j}, i + j + 1 = length l →
    l.reverse[i]? = l[j]? := by
  first | exact getElem?_reverse'_xax  | exact getElem?_reverse'_xax | (apply getElem?_reverse'_xax <;> assumption)

axiom getElem?_reverse_xax {l : List α} {i} (h : i < length l) :
    l.reverse[i]? = l[l.length - 1 - i]?
theorem getElem?_reverse {l : List α} {i} (h : i < length l) :
    l.reverse[i]? = l[l.length - 1 - i]? := by
  first | exact getElem?_reverse_xax (l := l) (h := h) | exact getElem?_reverse_xax | (apply getElem?_reverse_xax <;> assumption)

axiom getElem_reverse_xax {l : List α} {i} (h : i < l.reverse.length) :
    l.reverse[i] = l[l.length - 1 - i]'(by grind)
theorem getElem_reverse {l : List α} {i} (h : i < l.reverse.length) :
    l.reverse[i] = l[l.length - 1 - i]'(by grind) := by
  first | exact getElem_reverse_xax (l := l) (h := h) | exact getElem_reverse_xax | (apply getElem_reverse_xax <;> assumption)

axiom getLast?_reverse_xax {l : List α} : l.reverse.getLast? = l.head?
theorem getLast?_reverse {l : List α} : l.reverse.getLast? = l.head? := by
  first | exact getLast?_reverse_xax (l := l) | exact getLast?_reverse_xax | (apply getLast?_reverse_xax <;> assumption)

axiom head?_reverse_xax {l : List α} : l.reverse.head? = l.getLast?
theorem head?_reverse {l : List α} : l.reverse.head? = l.getLast? := by
  first | exact head?_reverse_xax (l := l) | exact head?_reverse_xax | (apply head?_reverse_xax <;> assumption)
-- @end

-- @problem gt_list3_L270
-- @category grind-tests-list
-- @uses gtpre_list3_L270
-- @note grind tests v4.37.0-rc1 tests/elab/grind_list3.lean:270
{l : List α} {a : α} (h : a ∈ getLast? l) : a ∈ l
-- @end

-- @preamble gtpre_list3_L428
open List Nat


namespace Hidden



axiom getElem?_eq_some_iff_xax {l : List α} : l[i]? = some a ↔ ∃ h : i < l.length, l[i] = a
theorem getElem?_eq_some_iff {l : List α} : l[i]? = some a ↔ ∃ h : i < l.length, l[i] = a := by
  first | exact getElem?_eq_some_iff_xax (l := l) | exact getElem?_eq_some_iff_xax | (apply getElem?_eq_some_iff_xax <;> assumption)

axiom some_eq_getElem?_iff_xax {l : List α} : some a = l[i]? ↔ ∃ h : i < l.length, l[i] = a
theorem some_eq_getElem?_iff {l : List α} : some a = l[i]? ↔ ∃ h : i < l.length, l[i] = a := by
  first | exact some_eq_getElem?_iff_xax (l := l) | exact some_eq_getElem?_iff_xax | (apply some_eq_getElem?_iff_xax <;> assumption)

axiom some_getElem_eq_getElem?_iff_xax {xs : List α} {i : Nat} (h : i < xs.length) :
    (some xs[i] = xs[i]?) ↔ True
theorem some_getElem_eq_getElem?_iff {xs : List α} {i : Nat} (h : i < xs.length) :
    (some xs[i] = xs[i]?) ↔ True := by
  first | exact some_getElem_eq_getElem?_iff_xax (xs := xs) (i := i) (h := h) | exact some_getElem_eq_getElem?_iff_xax | (apply some_getElem_eq_getElem?_iff_xax <;> assumption)

axiom getElem?_eq_some_getElem_iff_xax {xs : List α} {i : Nat} (h : i < xs.length) :
    (xs[i]? = some xs[i]) ↔ True
theorem getElem?_eq_some_getElem_iff {xs : List α} {i : Nat} (h : i < xs.length) :
    (xs[i]? = some xs[i]) ↔ True := by
  first | exact getElem?_eq_some_getElem_iff_xax (xs := xs) (i := i) (h := h) | exact getElem?_eq_some_getElem_iff_xax | (apply getElem?_eq_some_getElem_iff_xax <;> assumption)

axiom getElem_eq_iff_xax {l : List α} {i : Nat} (h : i < l.length) : l[i] = x ↔ l[i]? = some x
theorem getElem_eq_iff {l : List α} {i : Nat} (h : i < l.length) : l[i] = x ↔ l[i]? = some x := by
  first | exact getElem_eq_iff_xax (l := l) (i := i) (h := h) | exact getElem_eq_iff_xax | (apply getElem_eq_iff_xax <;> assumption)

axiom getElem_eq_getElem?_get_xax {l : List α} {i : Nat} (h : i < l.length) :
    l[i] = l[i]?.get (by simp [h])
theorem getElem_eq_getElem?_get {l : List α} {i : Nat} (h : i < l.length) :
    l[i] = l[i]?.get (by simp [h]) := by
  first | exact getElem_eq_getElem?_get_xax (l := l) (i := i) (h := h) | exact getElem_eq_getElem?_get_xax | (apply getElem_eq_getElem?_get_xax <;> assumption)

axiom getD_getElem?_xax {l : List α} {i : Nat} {d : α} :
    l[i]?.getD d = if p : i < l.length then l[i]'p else d
theorem getD_getElem? {l : List α} {i : Nat} {d : α} :
    l[i]?.getD d = if p : i < l.length then l[i]'p else d := by
  first | exact getD_getElem?_xax (l := l) (i := i) (d := d) | exact getD_getElem?_xax | (apply getD_getElem?_xax <;> assumption)

axiom getElem_singleton_xax {a : α} {i : Nat} (h : i < 1) : [a][i] = a
theorem getElem_singleton {a : α} {i : Nat} (h : i < 1) : [a][i] = a := by
  first | exact getElem_singleton_xax (a := a) (i := i) (h := h) | exact getElem_singleton_xax | (apply getElem_singleton_xax <;> assumption)

axiom getElem?_singleton_xax {a : α} {i : Nat} : [a][i]? = if i = 0 then some a else none
theorem getElem?_singleton {a : α} {i : Nat} : [a][i]? = if i = 0 then some a else none := by
  first | exact getElem?_singleton_xax (a := a) (i := i) | exact getElem?_singleton_xax | (apply getElem?_singleton_xax <;> assumption)

axiom getElem_zero_xax {l : List α} (h : 0 < l.length) : l[0] = l.head (length_pos_iff.mp h)
theorem getElem_zero {l : List α} (h : 0 < l.length) : l[0] = l.head (length_pos_iff.mp h) := by
  first | exact getElem_zero_xax (l := l) (h := h) | exact getElem_zero_xax | (apply getElem_zero_xax <;> assumption)

axiom ext_getElem_xax {l₁ l₂ : List α} (hl : length l₁ = length l₂)
    (h : ∀ (i : Nat) (h₁ : i < l₁.length) (h₂ : i < l₂.length), l₁[i]'h₁ = l₂[i]'h₂) : l₁ = l₂
theorem ext_getElem {l₁ l₂ : List α} (hl : length l₁ = length l₂)
    (h : ∀ (i : Nat) (h₁ : i < l₁.length) (h₂ : i < l₂.length), l₁[i]'h₁ = l₂[i]'h₂) : l₁ = l₂ := by
  first | exact ext_getElem_xax (l₁ := l₁) (l₂ := l₂) (hl := hl) (h := h) | exact ext_getElem_xax | (apply ext_getElem_xax <;> assumption)

axiom getElem_concat_length_xax {l : List α} {a : α} {i : Nat} (h : i = l.length) (w) :
    (l ++ [a])[i]'w = a
theorem getElem_concat_length {l : List α} {a : α} {i : Nat} (h : i = l.length) (w) :
    (l ++ [a])[i]'w = a := by
  first | exact getElem_concat_length_xax (l := l) (a := a) (i := i) (h := h) | exact getElem_concat_length_xax | (apply getElem_concat_length_xax <;> assumption)

axiom exists_mem_cons_xax {p : α → Prop} {a : α} {l : List α} :
    (∃ x, ∃ _ : x ∈ a :: l, p x) ↔ p a ∨ ∃ x, ∃ _ : x ∈ l, p x
theorem exists_mem_cons {p : α → Prop} {a : α} {l : List α} :
    (∃ x, ∃ _ : x ∈ a :: l, p x) ↔ p a ∨ ∃ x, ∃ _ : x ∈ l, p x := by
  first | exact exists_mem_cons_xax (p := p) (a := a) (l := l) | exact exists_mem_cons_xax | (apply exists_mem_cons_xax <;> assumption)

axiom getElem?_of_mem_xax {a} {l : List α} (h : a ∈ l) : ∃ i : Nat, l[i]? = some a
theorem getElem?_of_mem {a} {l : List α} (h : a ∈ l) : ∃ i : Nat, l[i]? = some a := by
  first | exact getElem?_of_mem_xax (l := l) (h := h) | exact getElem?_of_mem_xax | (apply getElem?_of_mem_xax <;> assumption)

axiom any_eq_xax {l : List α} : l.any p = decide (∃ x, x ∈ l ∧ p x)
theorem any_eq {l : List α} : l.any p = decide (∃ x, x ∈ l ∧ p x) := by
  first | exact any_eq_xax (l := l) | exact any_eq_xax | (apply any_eq_xax <;> assumption)

axiom all_eq_xax {l : List α} : l.all p = decide (∀ x, x ∈ l → p x)
theorem all_eq {l : List α} : l.all p = decide (∀ x, x ∈ l → p x) := by
  first | exact all_eq_xax (l := l) | exact all_eq_xax | (apply all_eq_xax <;> assumption)

axiom decide_exists_mem_xax {l : List α} {p : α → Prop} [DecidablePred p] :
    decide (∃ x, x ∈ l ∧ p x) = l.any p
theorem decide_exists_mem {l : List α} {p : α → Prop} [DecidablePred p] :
    decide (∃ x, x ∈ l ∧ p x) = l.any p := by
  first | exact decide_exists_mem_xax (l := l) (p := p) | exact decide_exists_mem_xax | (apply decide_exists_mem_xax <;> assumption)

axiom decide_forall_mem_xax {l : List α} {p : α → Prop} [DecidablePred p] :
    decide (∀ x, x ∈ l → p x) = l.all p
theorem decide_forall_mem {l : List α} {p : α → Prop} [DecidablePred p] :
    decide (∀ x, x ∈ l → p x) = l.all p := by
  first | exact decide_forall_mem_xax (l := l) (p := p) | exact decide_forall_mem_xax | (apply decide_forall_mem_xax <;> assumption)

axiom any_eq_true_xax {l : List α} : l.any p = true ↔ ∃ x, x ∈ l ∧ p x
theorem any_eq_true {l : List α} : l.any p = true ↔ ∃ x, x ∈ l ∧ p x := by
  first | exact any_eq_true_xax (l := l) | exact any_eq_true_xax | (apply any_eq_true_xax <;> assumption)

axiom all_eq_true_xax {l : List α} : l.all p = true ↔ ∀ x, x ∈ l → p x
theorem all_eq_true {l : List α} : l.all p = true ↔ ∀ x, x ∈ l → p x := by
  first | exact all_eq_true_xax (l := l) | exact all_eq_true_xax | (apply all_eq_true_xax <;> assumption)

axiom any_eq_false_xax {l : List α} : l.any p = false ↔ ∀ x, x ∈ l → ¬p x
theorem any_eq_false {l : List α} : l.any p = false ↔ ∀ x, x ∈ l → ¬p x := by
  first | exact any_eq_false_xax (l := l) | exact any_eq_false_xax | (apply any_eq_false_xax <;> assumption)

axiom all_eq_false_xax {l : List α} : l.all p = false ↔ ∃ x, x ∈ l ∧ ¬p x
theorem all_eq_false {l : List α} : l.all p = false ↔ ∃ x, x ∈ l ∧ ¬p x := by
  first | exact all_eq_false_xax (l := l) | exact all_eq_false_xax | (apply all_eq_false_xax <;> assumption)

axiom all_bne_xax [BEq α] {l : List α} : (l.all fun x => a != x) = !l.contains a
theorem all_bne [BEq α] {l : List α} : (l.all fun x => a != x) = !l.contains a := by
  first | exact all_bne_xax (l := l) | exact all_bne_xax | (apply all_bne_xax <;> assumption)

axiom getElem?_set_self'_xax {l : List α} {i : Nat} {a : α} :
    (set l i a)[i]? = Function.const _ a <$> l[i]?
theorem getElem?_set_self' {l : List α} {i : Nat} {a : α} :
    (set l i a)[i]? = Function.const _ a <$> l[i]? := by
  first | exact getElem?_set_self'_xax (l := l) (i := i) (a := a) | exact getElem?_set_self'_xax | (apply getElem?_set_self'_xax <;> assumption)

axiom getElem?_set'_xax {l : List α} {i j : Nat} {a : α} :
    (set l i a)[j]? = if i = j then Function.const _ a <$> l[j]? else l[j]?
theorem getElem?_set' {l : List α} {i j : Nat} {a : α} :
    (set l i a)[j]? = if i = j then Function.const _ a <$> l[j]? else l[j]? := by
  first | exact getElem?_set'_xax (l := l) (i := i) (j := j) (a := a) | exact getElem?_set'_xax | (apply getElem?_set'_xax <;> assumption)

axiom _root_.List.length_pos_of_ne_nil_xax {l : List α} (h : l ≠ []) : 0 < l.length
theorem _root_.List.length_pos_of_ne_nil {l : List α} (h : l ≠ []) : 0 < l.length := by
  first | exact _root_.List.length_pos_of_ne_nil_xax (l := l) (h := h) | exact _root_.List.length_pos_of_ne_nil_xax | (apply _root_.List.length_pos_of_ne_nil_xax <;> assumption)

axiom getLast_eq_getLastD_xax {a l} (h) : @getLast α (a::l) h = getLastD l a
theorem getLast_eq_getLastD {a l} (h) : @getLast α (a::l) h = getLastD l a := by
  first | exact getLast_eq_getLastD_xax  | exact getLast_eq_getLastD_xax | (apply getLast_eq_getLastD_xax <;> assumption)

axiom getLast!_cons_eq_getLastD_xax [Inhabited α] : @getLast! α _ (a::l) = getLastD l a
theorem getLast!_cons_eq_getLastD [Inhabited α] : @getLast! α _ (a::l) = getLastD l a := by
  first | exact getLast!_cons_eq_getLastD_xax  | exact getLast!_cons_eq_getLastD_xax | (apply getLast!_cons_eq_getLastD_xax <;> assumption)

axiom getElem_cons_length_xax {x : α} {xs : List α} {i : Nat} (h : i = xs.length) :
    (x :: xs)[i]'(by simp [h]) = (x :: xs).getLast (cons_ne_nil x xs)
theorem getElem_cons_length {x : α} {xs : List α} {i : Nat} (h : i = xs.length) :
    (x :: xs)[i]'(by simp [h]) = (x :: xs).getLast (cons_ne_nil x xs) := by
  first | exact getElem_cons_length_xax (x := x) (xs := xs) (i := i) (h := h) | exact getElem_cons_length_xax | (apply getElem_cons_length_xax <;> assumption)

axiom getLast_eq_iff_getLast?_eq_some_xax {xs : List α} (h) :
    xs.getLast h = a ↔ xs.getLast? = some a
theorem getLast_eq_iff_getLast?_eq_some {xs : List α} (h) :
    xs.getLast h = a ↔ xs.getLast? = some a := by
  first | exact getLast_eq_iff_getLast?_eq_some_xax (xs := xs) | exact getLast_eq_iff_getLast?_eq_some_xax | (apply getLast_eq_iff_getLast?_eq_some_xax <;> assumption)

axiom getLast!_nil_xax [Inhabited α] : ([] : List α).getLast! = default
theorem getLast!_nil [Inhabited α] : ([] : List α).getLast! = default := by
  first | exact getLast!_nil_xax  | exact getLast!_nil_xax | (apply getLast!_nil_xax <;> assumption)

axiom getLast!_eq_getLast?_getD_xax [Inhabited α] {l : List α} : getLast! l = (getLast? l).getD default
theorem getLast!_eq_getLast?_getD [Inhabited α] {l : List α} : getLast! l = (getLast? l).getD default := by
  first | exact getLast!_eq_getLast?_getD_xax (l := l) | exact getLast!_eq_getLast?_getD_xax | (apply getLast!_eq_getLast?_getD_xax <;> assumption)

axiom getLast!_eq_getElem!_xax [Inhabited α] {l : List α} : l.getLast! = l[l.length - 1]!
theorem getLast!_eq_getElem! [Inhabited α] {l : List α} : l.getLast! = l[l.length - 1]! := by
  first | exact getLast!_eq_getElem!_xax (l := l) | exact getLast!_eq_getElem!_xax | (apply getLast!_eq_getElem!_xax <;> assumption)

axiom mem_map_xax {f : α → β} {l : List α} : b ∈ l.map f ↔ ∃ a, a ∈ l ∧ f a = b
theorem mem_map {f : α → β} {l : List α} : b ∈ l.map f ↔ ∃ a, a ∈ l ∧ f a = b := by
  first | exact mem_map_xax (f := f) (l := l) | exact mem_map_xax | (apply mem_map_xax <;> assumption)

axiom forall_mem_map_xax {f : α → β} {l : List α} {P : β → Prop} :
    (∀ (i) (_ : i ∈ l.map f), P i) ↔ ∀ (j) (_ : j ∈ l), P (f j)
theorem forall_mem_map {f : α → β} {l : List α} {P : β → Prop} :
    (∀ (i) (_ : i ∈ l.map f), P i) ↔ ∀ (j) (_ : j ∈ l), P (f j) := by
  first | exact forall_mem_map_xax (f := f) (l := l) (P := P) | exact forall_mem_map_xax | (apply forall_mem_map_xax <;> assumption)

axiom map_inj_right_xax {f : α → β} (w : ∀ x y, f x = f y → x = y) : map f l = map f l' ↔ l = l'
theorem map_inj_right {f : α → β} (w : ∀ x y, f x = f y → x = y) : map f l = map f l' ↔ l = l' := by
  first | exact map_inj_right_xax (f := f) (w := w) | exact map_inj_right_xax | (apply map_inj_right_xax <;> assumption)

axiom map_eq_cons_iff_xax {f : α → β} {l : List α} :
    map f l = b :: l₂ ↔ ∃ a l₁, l = a :: l₁ ∧ f a = b ∧ map f l₁ = l₂
theorem map_eq_cons_iff {f : α → β} {l : List α} :
    map f l = b :: l₂ ↔ ∃ a l₁, l = a :: l₁ ∧ f a = b ∧ map f l₁ = l₂ := by
  first | exact map_eq_cons_iff_xax (f := f) (l := l) | exact map_eq_cons_iff_xax | (apply map_eq_cons_iff_xax <;> assumption)

axiom getLast_map_xax {f : α → β} {l : List α} (h) :
    getLast (map f l) h = f (getLast l (by simpa using h))
theorem getLast_map {f : α → β} {l : List α} (h) :
    getLast (map f l) h = f (getLast l (by simpa using h)) := by
  first | exact getLast_map_xax (f := f) (l := l) | exact getLast_map_xax | (apply getLast_map_xax <;> assumption)

axiom getLast?_map_xax {f : α → β} {l : List α} : (map f l).getLast? = l.getLast?.map f
theorem getLast?_map {f : α → β} {l : List α} : (map f l).getLast? = l.getLast?.map f := by
  first | exact getLast?_map_xax (f := f) (l := l) | exact getLast?_map_xax | (apply getLast?_map_xax <;> assumption)

axiom length_filter_eq_length_iff_xax {l} : (filter p l).length = l.length ↔ ∀ a ∈ l, p a
theorem length_filter_eq_length_iff {l} : (filter p l).length = l.length ↔ ∀ a ∈ l, p a := by
  first | exact length_filter_eq_length_iff_xax  | exact length_filter_eq_length_iff_xax | (apply length_filter_eq_length_iff_xax <;> assumption)

axiom filterMap_length_eq_length_xax {l} :
    (filterMap f l).length = l.length ↔ ∀ a ∈ l, (f a).isSome
theorem filterMap_length_eq_length {l} :
    (filterMap f l).length = l.length ↔ ∀ a ∈ l, (f a).isSome := by
  first | exact filterMap_length_eq_length_xax  | exact filterMap_length_eq_length_xax | (apply filterMap_length_eq_length_xax <;> assumption)

axiom filterMap_eq_filter_xax {p : α → Bool} :
    filterMap (Option.guard (p ·)) = filter p
theorem filterMap_eq_filter {p : α → Bool} :
    filterMap (Option.guard (p ·)) = filter p := by
  first | exact filterMap_eq_filter_xax (p := p) | exact filterMap_eq_filter_xax | (apply filterMap_eq_filter_xax <;> assumption)

axiom mem_filterMap_xax {f : α → Option β} {l : List α} {b : β} :
    b ∈ filterMap f l ↔ ∃ a, a ∈ l ∧ f a = some b
theorem mem_filterMap {f : α → Option β} {l : List α} {b : β} :
    b ∈ filterMap f l ↔ ∃ a, a ∈ l ∧ f a = some b := by
  first | exact mem_filterMap_xax (f := f) (l := l) (b := b) | exact mem_filterMap_xax | (apply mem_filterMap_xax <;> assumption)

axiom filterMap_eq_nil_iff_xax {l} : filterMap f l = [] ↔ ∀ a ∈ l, f a = none
theorem filterMap_eq_nil_iff {l} : filterMap f l = [] ↔ ∀ a ∈ l, f a = none := by
  first | exact filterMap_eq_nil_iff_xax  | exact filterMap_eq_nil_iff_xax | (apply filterMap_eq_nil_iff_xax <;> assumption)

axiom append_of_mem_xax {a : α} {l : List α} : a ∈ l → ∃ s t : List α, l = s ++ a :: t
theorem append_of_mem {a : α} {l : List α} : a ∈ l → ∃ s t : List α, l = s ++ a :: t := by
  first | exact append_of_mem_xax (a := a) (l := l) | exact append_of_mem_xax | (apply append_of_mem_xax <;> assumption)

axiom mem_iff_append_xax {a : α} {l : List α} : a ∈ l ↔ ∃ s t : List α, l = s ++ a :: t
theorem mem_iff_append {a : α} {l : List α} : a ∈ l ↔ ∃ s t : List α, l = s ++ a :: t := by
  first | exact mem_iff_append_xax (a := a) (l := l) | exact mem_iff_append_xax | (apply mem_iff_append_xax <;> assumption)

axiom forall_mem_append_xax {p : α → Prop} {l₁ l₂ : List α} :
    (∀ (x) (_ : x ∈ l₁ ++ l₂), p x) ↔ (∀ (x) (_ : x ∈ l₁), p x) ∧ (∀ (x) (_ : x ∈ l₂), p x)
theorem forall_mem_append {p : α → Prop} {l₁ l₂ : List α} :
    (∀ (x) (_ : x ∈ l₁ ++ l₂), p x) ↔ (∀ (x) (_ : x ∈ l₁), p x) ∧ (∀ (x) (_ : x ∈ l₂), p x) := by
  first | exact forall_mem_append_xax (p := p) (l₁ := l₁) (l₂ := l₂) | exact forall_mem_append_xax | (apply forall_mem_append_xax <;> assumption)

axiom getElem_append_right'_xax (l₁ : List α) {l₂ : List α} {i : Nat} (hi : i < l₂.length) :
    l₂[i] = (l₁ ++ l₂)[i + l₁.length]'(by grind)
theorem getElem_append_right' (l₁ : List α) {l₂ : List α} {i : Nat} (hi : i < l₂.length) :
    l₂[i] = (l₁ ++ l₂)[i + l₁.length]'(by grind) := by
  first | exact getElem_append_right'_xax (l₁ := l₁) (l₂ := l₂) (i := i) (hi := hi) | exact getElem_append_right'_xax | (apply getElem_append_right'_xax <;> assumption)

axiom getElem_of_append_xax {l : List α} (eq : l = l₁ ++ a :: l₂) (h : l₁.length = i) :
    l[i]'(by grind) = a
theorem getElem_of_append {l : List α} (eq : l = l₁ ++ a :: l₂) (h : l₁.length = i) :
    l[i]'(by grind) = a := by
  first | exact getElem_of_append_xax (l := l) (eq := eq) (h := h) | exact getElem_of_append_xax | (apply getElem_of_append_xax <;> assumption)

axiom append_eq_append_iff_xax {ws xs ys zs : List α} :
    ws ++ xs = ys ++ zs ↔ (∃ as, ys = ws ++ as ∧ xs = as ++ zs) ∨ ∃ bs, ws = ys ++ bs ∧ zs = bs ++ xs
theorem append_eq_append_iff {ws xs ys zs : List α} :
    ws ++ xs = ys ++ zs ↔ (∃ as, ys = ws ++ as ∧ xs = as ++ zs) ∨ ∃ bs, ws = ys ++ bs ∧ zs = bs ++ xs := by
  first | exact append_eq_append_iff_xax (ws := ws) (xs := xs) (ys := ys) (zs := zs) | exact append_eq_append_iff_xax | (apply append_eq_append_iff_xax <;> assumption)

axiom concat_append_xax {a : α} {l₁ l₂ : List α} : concat l₁ a ++ l₂ = l₁ ++ a :: l₂
theorem concat_append {a : α} {l₁ l₂ : List α} : concat l₁ a ++ l₂ = l₁ ++ a :: l₂ := by
  first | exact concat_append_xax (a := a) (l₁ := l₁) (l₂ := l₂) | exact concat_append_xax | (apply concat_append_xax <;> assumption)

axiom append_concat_xax {a : α} {l₁ l₂ : List α} : l₁ ++ concat l₂ a = concat (l₁ ++ l₂) a
theorem append_concat {a : α} {l₁ l₂ : List α} : l₁ ++ concat l₂ a = concat (l₁ ++ l₂) a := by
  first | exact append_concat_xax (a := a) (l₁ := l₁) (l₂ := l₂) | exact append_concat_xax | (apply append_concat_xax <;> assumption)

axiom map_concat_xax {f : α → β} {a : α} {l : List α} : map f (concat l a) = concat (map f l) (f a)
theorem map_concat {f : α → β} {a : α} {l : List α} : map f (concat l a) = concat (map f l) (f a) := by
  first | exact map_concat_xax (f := f) (a := a) (l := l) | exact map_concat_xax | (apply map_concat_xax <;> assumption)

axiom flatMap_map_xax (f : α → β) (g : β → List γ) (l : List α) :
    (map f l).flatMap g = l.flatMap (fun a => g (f a))
theorem flatMap_map (f : α → β) (g : β → List γ) (l : List α) :
    (map f l).flatMap g = l.flatMap (fun a => g (f a)) := by
  first | exact flatMap_map_xax (f := f) (g := g) (l := l) | exact flatMap_map_xax | (apply flatMap_map_xax <;> assumption)

axiom flatMap_eq_foldl_xax {f : α → List β} {l : List α} :
    l.flatMap f = l.foldl (fun acc a => acc ++ f a) []
theorem flatMap_eq_foldl {f : α → List β} {l : List α} :
    l.flatMap f = l.foldl (fun acc a => acc ++ f a) [] := by
  first | exact flatMap_eq_foldl_xax (f := f) (l := l) | exact flatMap_eq_foldl_xax | (apply flatMap_eq_foldl_xax <;> assumption)

axiom getElem?_replicate_xax : (replicate n a)[i]? = if i < n then some a else none
theorem getElem?_replicate : (replicate n a)[i]? = if i < n then some a else none := by
  first | exact getElem?_replicate_xax  | exact getElem?_replicate_xax | (apply getElem?_replicate_xax <;> assumption)

axiom filter_replicate_xax : (replicate n a).filter p = if p a then replicate n a else []
theorem filter_replicate : (replicate n a).filter p = if p a then replicate n a else [] := by
  first | exact filter_replicate_xax  | exact filter_replicate_xax | (apply filter_replicate_xax <;> assumption)

axiom filterMap_replicate_xax {f : α → Option β} :
    (replicate n a).filterMap f = match f a with | none => [] | .some b => replicate n b
theorem filterMap_replicate {f : α → Option β} :
    (replicate n a).filterMap f = match f a with | none => [] | .some b => replicate n b := by
  first | exact filterMap_replicate_xax (f := f) | exact filterMap_replicate_xax | (apply filterMap_replicate_xax <;> assumption)

axiom sum_replicate_nat_xax {n : Nat} {a : Nat} : (replicate n a).sum = n * a
theorem sum_replicate_nat {n : Nat} {a : Nat} : (replicate n a).sum = n * a := by
  first | exact sum_replicate_nat_xax (n := n) (a := a) | exact sum_replicate_nat_xax | (apply sum_replicate_nat_xax <;> assumption)

axiom getElem?_reverse'_xax : ∀ {l : List α} {i j}, i + j + 1 = length l →
    l.reverse[i]? = l[j]?
theorem getElem?_reverse' : ∀ {l : List α} {i j}, i + j + 1 = length l →
    l.reverse[i]? = l[j]? := by
  first | exact getElem?_reverse'_xax  | exact getElem?_reverse'_xax | (apply getElem?_reverse'_xax <;> assumption)

axiom getElem?_reverse_xax {l : List α} {i} (h : i < length l) :
    l.reverse[i]? = l[l.length - 1 - i]?
theorem getElem?_reverse {l : List α} {i} (h : i < length l) :
    l.reverse[i]? = l[l.length - 1 - i]? := by
  first | exact getElem?_reverse_xax (l := l) (h := h) | exact getElem?_reverse_xax | (apply getElem?_reverse_xax <;> assumption)

axiom getElem_reverse_xax {l : List α} {i} (h : i < l.reverse.length) :
    l.reverse[i] = l[l.length - 1 - i]'(by grind)
theorem getElem_reverse {l : List α} {i} (h : i < l.reverse.length) :
    l.reverse[i] = l[l.length - 1 - i]'(by grind) := by
  first | exact getElem_reverse_xax (l := l) (h := h) | exact getElem_reverse_xax | (apply getElem_reverse_xax <;> assumption)

axiom getLast?_reverse_xax {l : List α} : l.reverse.getLast? = l.head?
theorem getLast?_reverse {l : List α} : l.reverse.getLast? = l.head? := by
  first | exact getLast?_reverse_xax (l := l) | exact getLast?_reverse_xax | (apply getLast?_reverse_xax <;> assumption)

axiom head?_reverse_xax {l : List α} : l.reverse.head? = l.getLast?
theorem head?_reverse {l : List α} : l.reverse.head? = l.getLast? := by
  first | exact head?_reverse_xax (l := l) | exact head?_reverse_xax | (apply head?_reverse_xax <;> assumption)

axiom mem_of_mem_getLast?_xax {l : List α} {a : α} (h : a ∈ getLast? l) : a ∈ l
theorem mem_of_mem_getLast? {l : List α} {a : α} (h : a ∈ getLast? l) : a ∈ l := by
  first | exact mem_of_mem_getLast?_xax (l := l) (a := a) (h := h) | exact mem_of_mem_getLast?_xax | (apply mem_of_mem_getLast?_xax <;> assumption)

axiom filterMap_reverse_xax {f : α → Option β} {l : List α} : (l.reverse.filterMap f) = (l.filterMap f).reverse
theorem filterMap_reverse {f : α → Option β} {l : List α} : (l.reverse.filterMap f) = (l.filterMap f).reverse := by
  first | exact filterMap_reverse_xax (f := f) (l := l) | exact filterMap_reverse_xax | (apply filterMap_reverse_xax <;> assumption)

axiom foldlM_pure_xax [Monad m] [LawfulMonad m] {f : β → α → β} {b : β} {l : List α} :
    l.foldlM (m := m) (pure <| f · ·) b = pure (l.foldl f b)
theorem foldlM_pure [Monad m] [LawfulMonad m] {f : β → α → β} {b : β} {l : List α} :
    l.foldlM (m := m) (pure <| f · ·) b = pure (l.foldl f b) := by
  first | exact foldlM_pure_xax (f := f) (b := b) (l := l) | exact foldlM_pure_xax | (apply foldlM_pure_xax <;> assumption)

axiom foldrM_pure_xax [Monad m] [LawfulMonad m] {f : α → β → β} {b : β} {l : List α} :
    l.foldrM (m := m) (pure <| f · ·) b = pure (l.foldr f b)
theorem foldrM_pure [Monad m] [LawfulMonad m] {f : α → β → β} {b : β} {l : List α} :
    l.foldrM (m := m) (pure <| f · ·) b = pure (l.foldr f b) := by
  first | exact foldrM_pure_xax (f := f) (b := b) (l := l) | exact foldrM_pure_xax | (apply foldrM_pure_xax <;> assumption)

axiom foldl_eq_foldr_reverse_xax {l : List α} {f : β → α → β} {b : β} :
    l.foldl f b = l.reverse.foldr (fun x y => f y x) b
theorem foldl_eq_foldr_reverse {l : List α} {f : β → α → β} {b : β} :
    l.foldl f b = l.reverse.foldr (fun x y => f y x) b := by
  first | exact foldl_eq_foldr_reverse_xax (l := l) (f := f) (b := b) | exact foldl_eq_foldr_reverse_xax | (apply foldl_eq_foldr_reverse_xax <;> assumption)

axiom foldr_eq_foldl_reverse_xax {l : List α} {f : α → β → β} {b : β} :
    l.foldr f b = l.reverse.foldl (fun x y => f y x) b
theorem foldr_eq_foldl_reverse {l : List α} {f : α → β → β} {b : β} :
    l.foldr f b = l.reverse.foldl (fun x y => f y x) b := by
  first | exact foldr_eq_foldl_reverse_xax (l := l) (f := f) (b := b) | exact foldr_eq_foldl_reverse_xax | (apply foldr_eq_foldl_reverse_xax <;> assumption)

axiom foldl_assoc_xax {op : α → α → α} [ha : Std.Associative op]
    {l : List α} {a₁ a₂} : l.foldl op (op a₁ a₂) = op a₁ (l.foldl op a₂)
theorem foldl_assoc {op : α → α → α} [ha : Std.Associative op]
    {l : List α} {a₁ a₂} : l.foldl op (op a₁ a₂) = op a₁ (l.foldl op a₂) := by
  first | exact foldl_assoc_xax (op := op) (l := l) | exact foldl_assoc_xax | (apply foldl_assoc_xax <;> assumption)

axiom foldl_add_const_xax {l : List α} {a b : Nat} :
    l.foldl (fun x _ => x + a) b = b + a * l.length
theorem foldl_add_const {l : List α} {a b : Nat} :
    l.foldl (fun x _ => x + a) b = b + a * l.length := by
  first | exact foldl_add_const_xax (l := l) (a := a) (b := b) | exact foldl_add_const_xax | (apply foldl_add_const_xax <;> assumption)

axiom foldr_add_const_xax {l : List α} {a b : Nat} :
    l.foldr (fun _ x => x + a) b = b + a * l.length
theorem foldr_add_const {l : List α} {a b : Nat} :
    l.foldr (fun _ x => x + a) b = b + a * l.length := by
  first | exact foldr_add_const_xax (l := l) (a := a) (b := b) | exact foldr_add_const_xax | (apply foldr_add_const_xax <;> assumption)

axiom head_reverse_xax {l : List α} (h : l.reverse ≠ []) :
    l.reverse.head h = getLast l (by simp_all)
theorem head_reverse {l : List α} (h : l.reverse ≠ []) :
    l.reverse.head h = getLast l (by simp_all) := by
  first | exact head_reverse_xax (l := l) (h := h) | exact head_reverse_xax | (apply head_reverse_xax <;> assumption)

axiom mem_of_getLast?_xax {xs : List α} {a : α} (h : xs.getLast? = some a) : a ∈ xs
theorem mem_of_getLast? {xs : List α} {a : α} (h : xs.getLast? = some a) : a ∈ xs := by
  first | exact mem_of_getLast?_xax (xs := xs) (a := a) (h := h) | exact mem_of_getLast?_xax | (apply mem_of_getLast?_xax <;> assumption)

axiom getLast_reverse_xax {l : List α} (h : l.reverse ≠ []) :
    l.reverse.getLast h = l.head (by simp_all)
theorem getLast_reverse {l : List α} (h : l.reverse ≠ []) :
    l.reverse.getLast h = l.head (by simp_all) := by
  first | exact getLast_reverse_xax (l := l) (h := h) | exact getLast_reverse_xax | (apply getLast_reverse_xax <;> assumption)

axiom head_eq_getLast_reverse_xax {l : List α} (h : l ≠ []) :
    l.head h = l.reverse.getLast (by simp_all)
theorem head_eq_getLast_reverse {l : List α} (h : l ≠ []) :
    l.head h = l.reverse.getLast (by simp_all) := by
  first | exact head_eq_getLast_reverse_xax (l := l) (h := h) | exact head_eq_getLast_reverse_xax | (apply head_eq_getLast_reverse_xax <;> assumption)

axiom getLast_append_of_ne_nil_xax {l : List α} (h₁) (h₂ : l' ≠ []) :
    (l ++ l').getLast h₁ = l'.getLast h₂
theorem getLast_append_of_ne_nil {l : List α} (h₁) (h₂ : l' ≠ []) :
    (l ++ l').getLast h₁ = l'.getLast h₂ := by
  first | exact getLast_append_of_ne_nil_xax (l := l) (h₂ := h₂) | exact getLast_append_of_ne_nil_xax | (apply getLast_append_of_ne_nil_xax <;> assumption)

axiom getLast?_append_xax {l l' : List α} : (l ++ l').getLast? = l'.getLast?.or l.getLast?
theorem getLast?_append {l l' : List α} : (l ++ l').getLast? = l'.getLast?.or l.getLast? := by
  first | exact getLast?_append_xax (l := l) (l' := l') | exact getLast?_append_xax | (apply getLast?_append_xax <;> assumption)

axiom leftpad_prefix_xax {n : Nat} {a : α} {l : List α} :
    replicate (n - length l) a <+: leftpad n a l
theorem leftpad_prefix {n : Nat} {a : α} {l : List α} :
    replicate (n - length l) a <+: leftpad n a l := by
  first | exact leftpad_prefix_xax (n := n) (a := a) (l := l) | exact leftpad_prefix_xax | (apply leftpad_prefix_xax <;> assumption)

axiom leftpad_suffix_xax {n : Nat} {a : α} {l : List α} : l <:+ (leftpad n a l)
theorem leftpad_suffix {n : Nat} {a : α} {l : List α} : l <:+ (leftpad n a l) := by
  first | exact leftpad_suffix_xax (n := n) (a := a) (l := l) | exact leftpad_suffix_xax | (apply leftpad_suffix_xax <;> assumption)

axiom elem_cons_self_xax [BEq α] [LawfulBEq α] {a : α} : (a::as).elem a = true
theorem elem_cons_self [BEq α] [LawfulBEq α] {a : α} : (a::as).elem a = true := by
  first | exact elem_cons_self_xax (a := a) | exact elem_cons_self_xax | (apply elem_cons_self_xax <;> assumption)

axiom contains_iff_exists_mem_beq_xax [BEq α] {l : List α} {a : α} :
    l.contains a ↔ ∃ a' ∈ l, a == a'
theorem contains_iff_exists_mem_beq [BEq α] {l : List α} {a : α} :
    l.contains a ↔ ∃ a' ∈ l, a == a' := by
  first | exact contains_iff_exists_mem_beq_xax (l := l) (a := a) | exact contains_iff_exists_mem_beq_xax | (apply contains_iff_exists_mem_beq_xax <;> assumption)

axiom length_dropLast_xax {xs : List α} : xs.dropLast.length = xs.length - 1
theorem length_dropLast {xs : List α} : xs.dropLast.length = xs.length - 1 := by
  first | exact length_dropLast_xax (xs := xs) | exact length_dropLast_xax | (apply length_dropLast_xax <;> assumption)

axiom getElem_dropLast_xax : ∀ {xs : List α} {i : Nat} (h : i < xs.dropLast.length),
    xs.dropLast[i] = xs[i]'(by grind)
theorem getElem_dropLast : ∀ {xs : List α} {i : Nat} (h : i < xs.dropLast.length),
    xs.dropLast[i] = xs[i]'(by grind) := by
  first | exact getElem_dropLast_xax  | exact getElem_dropLast_xax | (apply getElem_dropLast_xax <;> assumption)

axiom head?_dropLast_xax {xs : List α} : xs.dropLast.head? = if 1 < xs.length then xs.head? else none
theorem head?_dropLast {xs : List α} : xs.dropLast.head? = if 1 < xs.length then xs.head? else none := by
  first | exact head?_dropLast_xax (xs := xs) | exact head?_dropLast_xax | (apply head?_dropLast_xax <;> assumption)

axiom getLast?_dropLast_xax {xs : List α} :
    xs.dropLast.getLast? = if xs.length ≤ 1 then none else xs[xs.length - 2]?
theorem getLast?_dropLast {xs : List α} :
    xs.dropLast.getLast? = if xs.length ≤ 1 then none else xs[xs.length - 2]? := by
  first | exact getLast?_dropLast_xax (xs := xs) | exact getLast?_dropLast_xax | (apply getLast?_dropLast_xax <;> assumption)

section replace

variable [BEq α]


axiom getElem?_replace_xax [LawfulBEq α] {l : List α} {i : Nat} :
    (l.replace a b)[i]? = if l[i]? == some a then if a ∈ l.take i then some a else some b else l[i]?
theorem getElem?_replace [LawfulBEq α] {l : List α} {i : Nat} :
    (l.replace a b)[i]? = if l[i]? == some a then if a ∈ l.take i then some a else some b else l[i]? := by
  first | exact getElem?_replace_xax (l := l) (i := i) | exact getElem?_replace_xax | (apply getElem?_replace_xax <;> assumption)

axiom getElem_replace_xax [LawfulBEq α] {l : List α} {i : Nat} (h : i < l.length) :
    (l.replace a b)[i]'(by grind) = if l[i] == a then if a ∈ l.take i then a else b else l[i]
theorem getElem_replace [LawfulBEq α] {l : List α} {i : Nat} (h : i < l.length) :
    (l.replace a b)[i]'(by grind) = if l[i] == a then if a ∈ l.take i then a else b else l[i] := by
  first | exact getElem_replace_xax (l := l) (i := i) (h := h) | exact getElem_replace_xax | (apply getElem_replace_xax <;> assumption)

axiom head?_replace_xax {l : List α} {a b : α} :
    (l.replace a b).head? = match l.head? with
      | none => none
      | some x => some (if a == x then b else x)
theorem head?_replace {l : List α} {a b : α} :
    (l.replace a b).head? = match l.head? with
      | none => none
      | some x => some (if a == x then b else x) := by
  first | exact head?_replace_xax (l := l) (a := a) (b := b) | exact head?_replace_xax | (apply head?_replace_xax <;> assumption)

axiom replace_take_xax {l : List α} {i : Nat} :
    (l.take i).replace a b = (l.replace a b).take i
theorem replace_take {l : List α} {i : Nat} :
    (l.take i).replace a b = (l.replace a b).take i := by
  first | exact replace_take_xax (l := l) (i := i) | exact replace_take_xax | (apply replace_take_xax <;> assumption)

axiom replace_replicate_ne_xax [LawfulBEq α] {a b c : α} (h : !b == a) :
    (replicate n a).replace b c = replicate n a
theorem replace_replicate_ne [LawfulBEq α] {a b c : α} (h : !b == a) :
    (replicate n a).replace b c = replicate n a := by
  first | exact replace_replicate_ne_xax (a := a) (b := b) (c := c) (h := h) | exact replace_replicate_ne_xax | (apply replace_replicate_ne_xax <;> assumption)

end replace


section insert

variable [BEq α]


variable [LawfulBEq α]


axiom getElem?_insert_xax {l : List α} {a : α} {i : Nat} :
    (l.insert a)[i]? = if a ∈ l then l[i]? else if i = 0 then some a else l[i-1]?
theorem getElem?_insert {l : List α} {a : α} {i : Nat} :
    (l.insert a)[i]? = if a ∈ l then l[i]? else if i = 0 then some a else l[i-1]? := by
  first | exact getElem?_insert_xax (l := l) (a := a) (i := i) | exact getElem?_insert_xax | (apply getElem?_insert_xax <;> assumption)

axiom getElem_insert_xax {l : List α} {a : α} {i : Nat} (h : i < l.length) :
    (l.insert a)[i]'(Nat.lt_of_lt_of_le h length_le_length_insert) =
      if a ∈ l then l[i] else if i = 0 then a else l[i-1]'(Nat.lt_of_le_of_lt (Nat.pred_le _) h)
theorem getElem_insert {l : List α} {a : α} {i : Nat} (h : i < l.length) :
    (l.insert a)[i]'(Nat.lt_of_lt_of_le h length_le_length_insert) =
      if a ∈ l then l[i] else if i = 0 then a else l[i-1]'(Nat.lt_of_le_of_lt (Nat.pred_le _) h) := by
  first | exact getElem_insert_xax (l := l) (a := a) (i := i) (h := h) | exact getElem_insert_xax | (apply getElem_insert_xax <;> assumption)

end insert


axiom any_replicate_xax {n : Nat} {a : α} :
    (replicate n a).any f = if n = 0 then false else f a
theorem any_replicate {n : Nat} {a : α} :
    (replicate n a).any f = if n = 0 then false else f a := by
  first | exact any_replicate_xax (n := n) (a := a) | exact any_replicate_xax | (apply any_replicate_xax <;> assumption)

axiom all_replicate_xax {n : Nat} {a : α} :
    (replicate n a).all f = if n = 0 then true else f a
theorem all_replicate {n : Nat} {a : α} :
    (replicate n a).all f = if n = 0 then true else f a := by
  first | exact all_replicate_xax (n := n) (a := a) | exact all_replicate_xax | (apply all_replicate_xax <;> assumption)

axiom any_insert_xax [BEq α] [LawfulBEq α] {l : List α} {a : α} :
    (l.insert a).any f = (f a || l.any f)
theorem any_insert [BEq α] [LawfulBEq α] {l : List α} {a : α} :
    (l.insert a).any f = (f a || l.any f) := by
  first | exact any_insert_xax (l := l) (a := a) | exact any_insert_xax | (apply any_insert_xax <;> assumption)
-- @end

-- @problem gt_list3_L428
-- @category grind-tests-list
-- @uses gtpre_list3_L428
-- @note grind tests v4.37.0-rc1 tests/elab/grind_list3.lean:428
[BEq α] [LawfulBEq α] {l : List α} {a : α} :
    (l.insert a).all f = (f a && l.all f)
-- @end

-- @preamble gtpre_list_count_L12
open List Nat


namespace List'


section countP

variable {p q : α → Bool}
-- @end

-- @problem gt_list_count_L12
-- @category grind-tests-list
-- @uses gtpre_list_count_L12
-- @note grind tests v4.37.0-rc1 tests/elab/grind_list_count.lean:12
: countP p [] = 0
-- @end

-- @preamble gtpre_list_count_L100
open List Nat


namespace List'


section countP

variable {p q : α → Bool}


axiom countP_nil_xax : countP p [] = 0
theorem countP_nil : countP p [] = 0 := by
  first | exact countP_nil_xax  | exact countP_nil_xax | (apply countP_nil_xax <;> assumption)

axiom countP_cons_of_pos_xax {l} (pa : p a) : countP p (a :: l) = countP p l + 1
theorem countP_cons_of_pos {l} (pa : p a) : countP p (a :: l) = countP p l + 1 := by
  first | exact countP_cons_of_pos_xax (pa := pa) | exact countP_cons_of_pos_xax | (apply countP_cons_of_pos_xax <;> assumption)

axiom countP_cons_of_neg_xax {l} (pa : ¬p a) : countP p (a :: l) = countP p l
theorem countP_cons_of_neg {l} (pa : ¬p a) : countP p (a :: l) = countP p l := by
  first | exact countP_cons_of_neg_xax (pa := pa) | exact countP_cons_of_neg_xax | (apply countP_cons_of_neg_xax <;> assumption)

axiom countP_cons_xax {a : α} {l : List α} : countP p (a :: l) = countP p l + if p a then 1 else 0
theorem countP_cons {a : α} {l : List α} : countP p (a :: l) = countP p l + if p a then 1 else 0 := by
  first | exact countP_cons_xax (a := a) (l := l) | exact countP_cons_xax | (apply countP_cons_xax <;> assumption)

axiom countP_singleton_xax {a : α} : countP p [a] = if p a then 1 else 0
theorem countP_singleton {a : α} : countP p [a] = if p a then 1 else 0 := by
  first | exact countP_singleton_xax (a := a) | exact countP_singleton_xax | (apply countP_singleton_xax <;> assumption)

axiom countP_eq_length_filter_xax {l : List α} : countP p l = length (filter p l)
theorem countP_eq_length_filter {l : List α} : countP p l = length (filter p l) := by
  first | exact countP_eq_length_filter_xax (l := l) | exact countP_eq_length_filter_xax | (apply countP_eq_length_filter_xax <;> assumption)

axiom countP_eq_length_filter'_xax : countP p = length ∘ filter p
theorem countP_eq_length_filter' : countP p = length ∘ filter p := by
  first | exact countP_eq_length_filter'_xax  | exact countP_eq_length_filter'_xax | (apply countP_eq_length_filter'_xax <;> assumption)

axiom countP_le_length_xax : countP p l ≤ l.length
theorem countP_le_length : countP p l ≤ l.length := by
  first | exact countP_le_length_xax  | exact countP_le_length_xax | (apply countP_le_length_xax <;> assumption)

axiom countP_append_xax {l₁ l₂ : List α} : countP p (l₁ ++ l₂) = countP p l₁ + countP p l₂
theorem countP_append {l₁ l₂ : List α} : countP p (l₁ ++ l₂) = countP p l₁ + countP p l₂ := by
  first | exact countP_append_xax (l₁ := l₁) (l₂ := l₂) | exact countP_append_xax | (apply countP_append_xax <;> assumption)

axiom countP_pos_iff_xax {p} : 0 < countP p l ↔ ∃ a ∈ l, p a
theorem countP_pos_iff {p} : 0 < countP p l ↔ ∃ a ∈ l, p a := by
  first | exact countP_pos_iff_xax  | exact countP_pos_iff_xax | (apply countP_pos_iff_xax <;> assumption)

axiom one_le_countP_iff_xax {p} : 1 ≤ countP p l ↔ ∃ a ∈ l, p a
theorem one_le_countP_iff {p} : 1 ≤ countP p l ↔ ∃ a ∈ l, p a := by
  first | exact one_le_countP_iff_xax  | exact one_le_countP_iff_xax | (apply one_le_countP_iff_xax <;> assumption)

axiom countP_eq_zero_xax {p} : countP p l = 0 ↔ ∀ a ∈ l, ¬p a
theorem countP_eq_zero {p} : countP p l = 0 ↔ ∀ a ∈ l, ¬p a := by
  first | exact countP_eq_zero_xax  | exact countP_eq_zero_xax | (apply countP_eq_zero_xax <;> assumption)

axiom countP_eq_length_xax {p} : countP p l = l.length ↔ ∀ a ∈ l, p a
theorem countP_eq_length {p} : countP p l = l.length ↔ ∀ a ∈ l, p a := by
  first | exact countP_eq_length_xax  | exact countP_eq_length_xax | (apply countP_eq_length_xax <;> assumption)

axiom countP_replicate_xax {p : α → Bool} {a : α} {n : Nat} :
    countP p (replicate n a) = if p a then n else 0
theorem countP_replicate {p : α → Bool} {a : α} {n : Nat} :
    countP p (replicate n a) = if p a then n else 0 := by
  first | exact countP_replicate_xax (p := p) (a := a) (n := n) | exact countP_replicate_xax | (apply countP_replicate_xax <;> assumption)

axiom boole_getElem_le_countP_xax {p : α → Bool} {l : List α} {i : Nat} (h : i < l.length) :
    (if p l[i] then 1 else 0) ≤ l.countP p
theorem boole_getElem_le_countP {p : α → Bool} {l : List α} {i : Nat} (h : i < l.length) :
    (if p l[i] then 1 else 0) ≤ l.countP p := by
  first | exact boole_getElem_le_countP_xax (p := p) (l := l) (i := i) (h := h) | exact boole_getElem_le_countP_xax | (apply boole_getElem_le_countP_xax <;> assumption)

axiom Sublist.countP_le_xax (s : l₁ <+ l₂) : countP p l₁ ≤ countP p l₂
theorem Sublist.countP_le (s : l₁ <+ l₂) : countP p l₁ ≤ countP p l₂ := by
  first | exact Sublist.countP_le_xax (s := s) | exact Sublist.countP_le_xax | (apply Sublist.countP_le_xax <;> assumption)

axiom IsPrefix.countP_le_xax (s : l₁ <+: l₂) : countP p l₁ ≤ countP p l₂
theorem IsPrefix.countP_le (s : l₁ <+: l₂) : countP p l₁ ≤ countP p l₂ := by
  first | exact IsPrefix.countP_le_xax (s := s) | exact IsPrefix.countP_le_xax | (apply IsPrefix.countP_le_xax <;> assumption)

axiom IsSuffix.countP_le_xax (s : l₁ <:+ l₂) : countP p l₁ ≤ countP p l₂
theorem IsSuffix.countP_le (s : l₁ <:+ l₂) : countP p l₁ ≤ countP p l₂ := by
  first | exact IsSuffix.countP_le_xax (s := s) | exact IsSuffix.countP_le_xax | (apply IsSuffix.countP_le_xax <;> assumption)

axiom IsInfix.countP_le_xax (s : l₁ <:+: l₂) : countP p l₁ ≤ countP p l₂
theorem IsInfix.countP_le (s : l₁ <:+: l₂) : countP p l₁ ≤ countP p l₂ := by
  first | exact IsInfix.countP_le_xax (s := s) | exact IsInfix.countP_le_xax | (apply IsInfix.countP_le_xax <;> assumption)

axiom countP_tail_le_xax (l) : countP p l.tail ≤ countP p l
theorem countP_tail_le (l) : countP p l.tail ≤ countP p l := by
  first | exact countP_tail_le_xax  | exact countP_tail_le_xax | (apply countP_tail_le_xax <;> assumption)

axiom countP_filter_xax {l : List α} :
    countP p (filter q l) = countP (fun a => p a && q a) l
theorem countP_filter {l : List α} :
    countP p (filter q l) = countP (fun a => p a && q a) l := by
  first | exact countP_filter_xax (l := l) | exact countP_filter_xax | (apply countP_filter_xax <;> assumption)

axiom countP_true_xax : (countP fun (_ : α) => true) = length
theorem countP_true : (countP fun (_ : α) => true) = length := by
  first | exact countP_true_xax  | exact countP_true_xax | (apply countP_true_xax <;> assumption)

axiom countP_false_xax : (countP fun (_ : α) => false) = Function.const _ 0
theorem countP_false : (countP fun (_ : α) => false) = Function.const _ 0 := by
  first | exact countP_false_xax  | exact countP_false_xax | (apply countP_false_xax <;> assumption)

axiom countP_map_xax {p : β → Bool} {f : α → β} {l} : countP p (map f l) = countP (p ∘ f) l
theorem countP_map {p : β → Bool} {f : α → β} {l} : countP p (map f l) = countP (p ∘ f) l := by
  first | exact countP_map_xax (p := p) (f := f) | exact countP_map_xax | (apply countP_map_xax <;> assumption)

axiom length_filterMap_eq_countP_xax {f : α → Option β} {l : List α} :
    (filterMap f l).length = countP (fun a => (f a).isSome) l
theorem length_filterMap_eq_countP {f : α → Option β} {l : List α} :
    (filterMap f l).length = countP (fun a => (f a).isSome) l := by
  first | exact length_filterMap_eq_countP_xax (f := f) (l := l) | exact length_filterMap_eq_countP_xax | (apply length_filterMap_eq_countP_xax <;> assumption)

axiom countP_filterMap_xax {p : β → Bool} {f : α → Option β} {l : List α} :
    countP p (filterMap f l) = countP (fun a => ((f a).map p).getD false) l
theorem countP_filterMap {p : β → Bool} {f : α → Option β} {l : List α} :
    countP p (filterMap f l) = countP (fun a => ((f a).map p).getD false) l := by
  first | exact countP_filterMap_xax (p := p) (f := f) (l := l) | exact countP_filterMap_xax | (apply countP_filterMap_xax <;> assumption)

axiom countP_flatten_xax {l : List (List α)} :
    countP p l.flatten = (l.map (countP p)).sum
theorem countP_flatten {l : List (List α)} :
    countP p l.flatten = (l.map (countP p)).sum := by
  first | exact countP_flatten_xax (l := l) | exact countP_flatten_xax | (apply countP_flatten_xax <;> assumption)

axiom countP_flatMap_xax {p : β → Bool} {l : List α} {f : α → List β} :
    countP p (l.flatMap f) = sum (map (countP p ∘ f) l)
theorem countP_flatMap {p : β → Bool} {l : List α} {f : α → List β} :
    countP p (l.flatMap f) = sum (map (countP p ∘ f) l) := by
  first | exact countP_flatMap_xax (p := p) (l := l) (f := f) | exact countP_flatMap_xax | (apply countP_flatMap_xax <;> assumption)
-- @end

-- @problem gt_list_count_L100
-- @category grind-tests-list
-- @uses gtpre_list_count_L100
-- @note grind tests v4.37.0-rc1 tests/elab/grind_list_count.lean:100
{l : List α} : countP p l.reverse = countP p l
-- @end

-- @preamble gtpre_list_count_L151
open List Nat


namespace List'


section countP

variable {p q : α → Bool}


axiom countP_nil_xax : countP p [] = 0
theorem countP_nil : countP p [] = 0 := by
  first | exact countP_nil_xax  | exact countP_nil_xax | (apply countP_nil_xax <;> assumption)

axiom countP_cons_of_pos_xax {l} (pa : p a) : countP p (a :: l) = countP p l + 1
theorem countP_cons_of_pos {l} (pa : p a) : countP p (a :: l) = countP p l + 1 := by
  first | exact countP_cons_of_pos_xax (pa := pa) | exact countP_cons_of_pos_xax | (apply countP_cons_of_pos_xax <;> assumption)

axiom countP_cons_of_neg_xax {l} (pa : ¬p a) : countP p (a :: l) = countP p l
theorem countP_cons_of_neg {l} (pa : ¬p a) : countP p (a :: l) = countP p l := by
  first | exact countP_cons_of_neg_xax (pa := pa) | exact countP_cons_of_neg_xax | (apply countP_cons_of_neg_xax <;> assumption)

axiom countP_cons_xax {a : α} {l : List α} : countP p (a :: l) = countP p l + if p a then 1 else 0
theorem countP_cons {a : α} {l : List α} : countP p (a :: l) = countP p l + if p a then 1 else 0 := by
  first | exact countP_cons_xax (a := a) (l := l) | exact countP_cons_xax | (apply countP_cons_xax <;> assumption)

axiom countP_singleton_xax {a : α} : countP p [a] = if p a then 1 else 0
theorem countP_singleton {a : α} : countP p [a] = if p a then 1 else 0 := by
  first | exact countP_singleton_xax (a := a) | exact countP_singleton_xax | (apply countP_singleton_xax <;> assumption)

axiom countP_eq_length_filter_xax {l : List α} : countP p l = length (filter p l)
theorem countP_eq_length_filter {l : List α} : countP p l = length (filter p l) := by
  first | exact countP_eq_length_filter_xax (l := l) | exact countP_eq_length_filter_xax | (apply countP_eq_length_filter_xax <;> assumption)

axiom countP_eq_length_filter'_xax : countP p = length ∘ filter p
theorem countP_eq_length_filter' : countP p = length ∘ filter p := by
  first | exact countP_eq_length_filter'_xax  | exact countP_eq_length_filter'_xax | (apply countP_eq_length_filter'_xax <;> assumption)

axiom countP_le_length_xax : countP p l ≤ l.length
theorem countP_le_length : countP p l ≤ l.length := by
  first | exact countP_le_length_xax  | exact countP_le_length_xax | (apply countP_le_length_xax <;> assumption)

axiom countP_append_xax {l₁ l₂ : List α} : countP p (l₁ ++ l₂) = countP p l₁ + countP p l₂
theorem countP_append {l₁ l₂ : List α} : countP p (l₁ ++ l₂) = countP p l₁ + countP p l₂ := by
  first | exact countP_append_xax (l₁ := l₁) (l₂ := l₂) | exact countP_append_xax | (apply countP_append_xax <;> assumption)

axiom countP_pos_iff_xax {p} : 0 < countP p l ↔ ∃ a ∈ l, p a
theorem countP_pos_iff {p} : 0 < countP p l ↔ ∃ a ∈ l, p a := by
  first | exact countP_pos_iff_xax  | exact countP_pos_iff_xax | (apply countP_pos_iff_xax <;> assumption)

axiom one_le_countP_iff_xax {p} : 1 ≤ countP p l ↔ ∃ a ∈ l, p a
theorem one_le_countP_iff {p} : 1 ≤ countP p l ↔ ∃ a ∈ l, p a := by
  first | exact one_le_countP_iff_xax  | exact one_le_countP_iff_xax | (apply one_le_countP_iff_xax <;> assumption)

axiom countP_eq_zero_xax {p} : countP p l = 0 ↔ ∀ a ∈ l, ¬p a
theorem countP_eq_zero {p} : countP p l = 0 ↔ ∀ a ∈ l, ¬p a := by
  first | exact countP_eq_zero_xax  | exact countP_eq_zero_xax | (apply countP_eq_zero_xax <;> assumption)

axiom countP_eq_length_xax {p} : countP p l = l.length ↔ ∀ a ∈ l, p a
theorem countP_eq_length {p} : countP p l = l.length ↔ ∀ a ∈ l, p a := by
  first | exact countP_eq_length_xax  | exact countP_eq_length_xax | (apply countP_eq_length_xax <;> assumption)

axiom countP_replicate_xax {p : α → Bool} {a : α} {n : Nat} :
    countP p (replicate n a) = if p a then n else 0
theorem countP_replicate {p : α → Bool} {a : α} {n : Nat} :
    countP p (replicate n a) = if p a then n else 0 := by
  first | exact countP_replicate_xax (p := p) (a := a) (n := n) | exact countP_replicate_xax | (apply countP_replicate_xax <;> assumption)

axiom boole_getElem_le_countP_xax {p : α → Bool} {l : List α} {i : Nat} (h : i < l.length) :
    (if p l[i] then 1 else 0) ≤ l.countP p
theorem boole_getElem_le_countP {p : α → Bool} {l : List α} {i : Nat} (h : i < l.length) :
    (if p l[i] then 1 else 0) ≤ l.countP p := by
  first | exact boole_getElem_le_countP_xax (p := p) (l := l) (i := i) (h := h) | exact boole_getElem_le_countP_xax | (apply boole_getElem_le_countP_xax <;> assumption)

axiom Sublist.countP_le_xax (s : l₁ <+ l₂) : countP p l₁ ≤ countP p l₂
theorem Sublist.countP_le (s : l₁ <+ l₂) : countP p l₁ ≤ countP p l₂ := by
  first | exact Sublist.countP_le_xax (s := s) | exact Sublist.countP_le_xax | (apply Sublist.countP_le_xax <;> assumption)

axiom IsPrefix.countP_le_xax (s : l₁ <+: l₂) : countP p l₁ ≤ countP p l₂
theorem IsPrefix.countP_le (s : l₁ <+: l₂) : countP p l₁ ≤ countP p l₂ := by
  first | exact IsPrefix.countP_le_xax (s := s) | exact IsPrefix.countP_le_xax | (apply IsPrefix.countP_le_xax <;> assumption)

axiom IsSuffix.countP_le_xax (s : l₁ <:+ l₂) : countP p l₁ ≤ countP p l₂
theorem IsSuffix.countP_le (s : l₁ <:+ l₂) : countP p l₁ ≤ countP p l₂ := by
  first | exact IsSuffix.countP_le_xax (s := s) | exact IsSuffix.countP_le_xax | (apply IsSuffix.countP_le_xax <;> assumption)

axiom IsInfix.countP_le_xax (s : l₁ <:+: l₂) : countP p l₁ ≤ countP p l₂
theorem IsInfix.countP_le (s : l₁ <:+: l₂) : countP p l₁ ≤ countP p l₂ := by
  first | exact IsInfix.countP_le_xax (s := s) | exact IsInfix.countP_le_xax | (apply IsInfix.countP_le_xax <;> assumption)

axiom countP_tail_le_xax (l) : countP p l.tail ≤ countP p l
theorem countP_tail_le (l) : countP p l.tail ≤ countP p l := by
  first | exact countP_tail_le_xax  | exact countP_tail_le_xax | (apply countP_tail_le_xax <;> assumption)

axiom countP_filter_xax {l : List α} :
    countP p (filter q l) = countP (fun a => p a && q a) l
theorem countP_filter {l : List α} :
    countP p (filter q l) = countP (fun a => p a && q a) l := by
  first | exact countP_filter_xax (l := l) | exact countP_filter_xax | (apply countP_filter_xax <;> assumption)

axiom countP_true_xax : (countP fun (_ : α) => true) = length
theorem countP_true : (countP fun (_ : α) => true) = length := by
  first | exact countP_true_xax  | exact countP_true_xax | (apply countP_true_xax <;> assumption)

axiom countP_false_xax : (countP fun (_ : α) => false) = Function.const _ 0
theorem countP_false : (countP fun (_ : α) => false) = Function.const _ 0 := by
  first | exact countP_false_xax  | exact countP_false_xax | (apply countP_false_xax <;> assumption)

axiom countP_map_xax {p : β → Bool} {f : α → β} {l} : countP p (map f l) = countP (p ∘ f) l
theorem countP_map {p : β → Bool} {f : α → β} {l} : countP p (map f l) = countP (p ∘ f) l := by
  first | exact countP_map_xax (p := p) (f := f) | exact countP_map_xax | (apply countP_map_xax <;> assumption)

axiom length_filterMap_eq_countP_xax {f : α → Option β} {l : List α} :
    (filterMap f l).length = countP (fun a => (f a).isSome) l
theorem length_filterMap_eq_countP {f : α → Option β} {l : List α} :
    (filterMap f l).length = countP (fun a => (f a).isSome) l := by
  first | exact length_filterMap_eq_countP_xax (f := f) (l := l) | exact length_filterMap_eq_countP_xax | (apply length_filterMap_eq_countP_xax <;> assumption)

axiom countP_filterMap_xax {p : β → Bool} {f : α → Option β} {l : List α} :
    countP p (filterMap f l) = countP (fun a => ((f a).map p).getD false) l
theorem countP_filterMap {p : β → Bool} {f : α → Option β} {l : List α} :
    countP p (filterMap f l) = countP (fun a => ((f a).map p).getD false) l := by
  first | exact countP_filterMap_xax (p := p) (f := f) (l := l) | exact countP_filterMap_xax | (apply countP_filterMap_xax <;> assumption)

axiom countP_flatten_xax {l : List (List α)} :
    countP p l.flatten = (l.map (countP p)).sum
theorem countP_flatten {l : List (List α)} :
    countP p l.flatten = (l.map (countP p)).sum := by
  first | exact countP_flatten_xax (l := l) | exact countP_flatten_xax | (apply countP_flatten_xax <;> assumption)

axiom countP_flatMap_xax {p : β → Bool} {l : List α} {f : α → List β} :
    countP p (l.flatMap f) = sum (map (countP p ∘ f) l)
theorem countP_flatMap {p : β → Bool} {l : List α} {f : α → List β} :
    countP p (l.flatMap f) = sum (map (countP p ∘ f) l) := by
  first | exact countP_flatMap_xax (p := p) (l := l) (f := f) | exact countP_flatMap_xax | (apply countP_flatMap_xax <;> assumption)

axiom countP_reverse_xax {l : List α} : countP p l.reverse = countP p l
theorem countP_reverse {l : List α} : countP p l.reverse = countP p l := by
  first | exact countP_reverse_xax (l := l) | exact countP_reverse_xax | (apply countP_reverse_xax <;> assumption)

axiom countP_mono_left_xax (h : ∀ x ∈ l, p x → q x) : countP p l ≤ countP q l
theorem countP_mono_left (h : ∀ x ∈ l, p x → q x) : countP p l ≤ countP q l := by
  first | exact countP_mono_left_xax (h := h) | exact countP_mono_left_xax | (apply countP_mono_left_xax <;> assumption)

axiom countP_congr_xax (h : ∀ x ∈ l, p x ↔ q x) : countP p l = countP q l
theorem countP_congr (h : ∀ x ∈ l, p x ↔ q x) : countP p l = countP q l := by
  first | exact countP_congr_xax (h := h) | exact countP_congr_xax | (apply countP_congr_xax <;> assumption)

axiom length_eq_countP_add_countP_xax (p : α → Bool) {l : List α} : length l = countP p l + countP (fun a => ¬p a) l
theorem length_eq_countP_add_countP (p : α → Bool) {l : List α} : length l = countP p l + countP (fun a => ¬p a) l := by
  first | exact length_eq_countP_add_countP_xax (p := p) (l := l) | exact length_eq_countP_add_countP_xax | (apply length_eq_countP_add_countP_xax <;> assumption)

end countP


section count

variable [BEq α]


axiom count_nil_xax {a : α} : count a [] = 0
theorem count_nil {a : α} : count a [] = 0 := by
  first | exact count_nil_xax (a := a) | exact count_nil_xax | (apply count_nil_xax <;> assumption)

axiom count_cons_xax {a b : α} {l : List α} :
    count a (b :: l) = count a l + if b == a then 1 else 0
theorem count_cons {a b : α} {l : List α} :
    count a (b :: l) = count a l + if b == a then 1 else 0 := by
  first | exact count_cons_xax (a := a) (b := b) (l := l) | exact count_cons_xax | (apply count_cons_xax <;> assumption)

axiom count_tail_xax {l : List α} (h : l ≠ []) (a : α) :
      l.tail.count a = l.count a - if l.head h == a then 1 else 0
theorem count_tail {l : List α} (h : l ≠ []) (a : α) :
      l.tail.count a = l.count a - if l.head h == a then 1 else 0 := by
  first | exact count_tail_xax (l := l) (h := h) (a := a) | exact count_tail_xax | (apply count_tail_xax <;> assumption)

axiom count_le_length_xax {a : α} {l : List α} : count a l ≤ l.length
theorem count_le_length {a : α} {l : List α} : count a l ≤ l.length := by
  first | exact count_le_length_xax (a := a) (l := l) | exact count_le_length_xax | (apply count_le_length_xax <;> assumption)

axiom Sublist.count_le_xax (a : α) (h : l₁ <+ l₂) : count a l₁ ≤ count a l₂
theorem Sublist.count_le (a : α) (h : l₁ <+ l₂) : count a l₁ ≤ count a l₂ := by
  first | exact Sublist.count_le_xax (a := a) (h := h) | exact Sublist.count_le_xax | (apply Sublist.count_le_xax <;> assumption)

axiom IsPrefix.count_le_xax (a : α) (h : l₁ <+: l₂) : count a l₁ ≤ count a l₂
theorem IsPrefix.count_le (a : α) (h : l₁ <+: l₂) : count a l₁ ≤ count a l₂ := by
  first | exact IsPrefix.count_le_xax (a := a) (h := h) | exact IsPrefix.count_le_xax | (apply IsPrefix.count_le_xax <;> assumption)

axiom IsSuffix.count_le_xax (a : α) (h : l₁ <:+ l₂) : count a l₁ ≤ count a l₂
theorem IsSuffix.count_le (a : α) (h : l₁ <:+ l₂) : count a l₁ ≤ count a l₂ := by
  first | exact IsSuffix.count_le_xax (a := a) (h := h) | exact IsSuffix.count_le_xax | (apply IsSuffix.count_le_xax <;> assumption)

axiom IsInfix.count_le_xax (a : α) (h : l₁ <:+: l₂) : count a l₁ ≤ count a l₂
theorem IsInfix.count_le (a : α) (h : l₁ <:+: l₂) : count a l₁ ≤ count a l₂ := by
  first | exact IsInfix.count_le_xax (a := a) (h := h) | exact IsInfix.count_le_xax | (apply IsInfix.count_le_xax <;> assumption)

axiom count_tail_le_xax {a : α} {l : List α} : count a l.tail ≤ count a l
theorem count_tail_le {a : α} {l : List α} : count a l.tail ≤ count a l := by
  first | exact count_tail_le_xax (a := a) (l := l) | exact count_tail_le_xax | (apply count_tail_le_xax <;> assumption)

axiom count_le_count_cons_xax {a b : α} {l : List α} : count a l ≤ count a (b :: l)
theorem count_le_count_cons {a b : α} {l : List α} : count a l ≤ count a (b :: l) := by
  first | exact count_le_count_cons_xax (a := a) (b := b) (l := l) | exact count_le_count_cons_xax | (apply count_le_count_cons_xax <;> assumption)

axiom count_singleton_xax {a b : α} : count a [b] = if b == a then 1 else 0
theorem count_singleton {a b : α} : count a [b] = if b == a then 1 else 0 := by
  first | exact count_singleton_xax (a := a) (b := b) | exact count_singleton_xax | (apply count_singleton_xax <;> assumption)

axiom count_append_xax {a : α} {l₁ l₂ : List α} : count a (l₁ ++ l₂) = count a l₁ + count a l₂
theorem count_append {a : α} {l₁ l₂ : List α} : count a (l₁ ++ l₂) = count a l₁ + count a l₂ := by
  first | exact count_append_xax (a := a) (l₁ := l₁) (l₂ := l₂) | exact count_append_xax | (apply count_append_xax <;> assumption)
-- @end

-- @problem gt_list_count_L151
-- @category grind-tests-list
-- @uses gtpre_list_count_L151
-- @note grind tests v4.37.0-rc1 tests/elab/grind_list_count.lean:151
{a : α} {l : List α} : count a l.reverse = count a l
-- @end

-- @problem gt_list_drop_take_L7
-- @category grind-tests-list
-- @note grind tests v4.37.0-rc1 tests/elab/grind_list_drop_take.lean:7
(as bs : List Nat) : ((as ++ bs).take (as ++ bs).length).sum = bs.sum + as.sum
-- @end

-- @preamble gtpre_list_erase_L11
section -- TODO: remove after `congr_eq` fixed

open List


axiom eraseP_eq_nil_iff_xax {xs : List α} {p : α → Bool} : xs.eraseP p = [] ↔ xs = [] ∨ ∃ x, p x ∧ xs = [x]
theorem eraseP_eq_nil_iff {xs : List α} {p : α → Bool} : xs.eraseP p = [] ↔ xs = [] ∨ ∃ x, p x ∧ xs = [x] := by
  first | exact eraseP_eq_nil_iff_xax (xs := xs) (p := p) | exact eraseP_eq_nil_iff_xax | (apply eraseP_eq_nil_iff_xax <;> assumption)

axiom eraseP_ne_nil_iff_xax {xs : List α} {p : α → Bool} : xs.eraseP p ≠ [] ↔ xs ≠ [] ∧ ∀ x, p x → xs ≠ [x]
theorem eraseP_ne_nil_iff {xs : List α} {p : α → Bool} : xs.eraseP p ≠ [] ↔ xs ≠ [] ∧ ∀ x, p x → xs ≠ [x] := by
  first | exact eraseP_ne_nil_iff_xax (xs := xs) (p := p) | exact eraseP_ne_nil_iff_xax | (apply eraseP_ne_nil_iff_xax <;> assumption)
-- @end

-- @problem gt_list_erase_L11
-- @category grind-tests-defs
-- @uses gtpre_list_erase_L11
-- @note grind tests v4.37.0-rc1 tests/elab/grind_list_erase.lean:11
(al : a ∈ l) (pa : p a) :
    length (l.eraseP p) = length l - 1
-- @end

-- @preamble gtpre_list_erase_L31
section -- TODO: remove after `congr_eq` fixed

open List


axiom eraseP_eq_nil_iff_xax {xs : List α} {p : α → Bool} : xs.eraseP p = [] ↔ xs = [] ∨ ∃ x, p x ∧ xs = [x]
theorem eraseP_eq_nil_iff {xs : List α} {p : α → Bool} : xs.eraseP p = [] ↔ xs = [] ∨ ∃ x, p x ∧ xs = [x] := by
  first | exact eraseP_eq_nil_iff_xax (xs := xs) (p := p) | exact eraseP_eq_nil_iff_xax | (apply eraseP_eq_nil_iff_xax <;> assumption)

axiom eraseP_ne_nil_iff_xax {xs : List α} {p : α → Bool} : xs.eraseP p ≠ [] ↔ xs ≠ [] ∧ ∀ x, p x → xs ≠ [x]
theorem eraseP_ne_nil_iff {xs : List α} {p : α → Bool} : xs.eraseP p ≠ [] ↔ xs ≠ [] ∧ ∀ x, p x → xs ≠ [x] := by
  first | exact eraseP_ne_nil_iff_xax (xs := xs) (p := p) | exact eraseP_ne_nil_iff_xax | (apply eraseP_ne_nil_iff_xax <;> assumption)

axiom length_eraseP_of_mem_xax (al : a ∈ l) (pa : p a) :
    length (l.eraseP p) = length l - 1
theorem length_eraseP_of_mem (al : a ∈ l) (pa : p a) :
    length (l.eraseP p) = length l - 1 := by
  first | exact length_eraseP_of_mem_xax (al := al) (pa := pa) | exact length_eraseP_of_mem_xax | (apply length_eraseP_of_mem_xax <;> assumption)

axiom eraseP_filterMap'_xax {f : α → Option β} {l : List α} :
    filterMap f (l.eraseP (fun x => match f x with | some y => p y | none => false)) = (filterMap f l).eraseP p
theorem eraseP_filterMap' {f : α → Option β} {l : List α} :
    filterMap f (l.eraseP (fun x => match f x with | some y => p y | none => false)) = (filterMap f l).eraseP p := by
  first | exact eraseP_filterMap'_xax (f := f) (l := l) | exact eraseP_filterMap'_xax | (apply eraseP_filterMap'_xax <;> assumption)

axiom eraseP_append_left_xax {a : α} (pa : p a) {l₁ : List α} {l₂} : a ∈ l₁ → (l₁ ++ l₂).eraseP p = l₁.eraseP p ++ l₂
theorem eraseP_append_left {a : α} (pa : p a) {l₁ : List α} {l₂} : a ∈ l₁ → (l₁ ++ l₂).eraseP p = l₁.eraseP p ++ l₂ := by
  first | exact eraseP_append_left_xax (a := a) (pa := pa) (l₁ := l₁) | exact eraseP_append_left_xax | (apply eraseP_append_left_xax <;> assumption)

axiom eraseP_append_right_xax {l₁ : List α} {l₂} (h : ∀ b ∈ l₁, ¬p b) :
    eraseP p (l₁ ++ l₂) = l₁ ++ l₂.eraseP p
theorem eraseP_append_right {l₁ : List α} {l₂} (h : ∀ b ∈ l₁, ¬p b) :
    eraseP p (l₁ ++ l₂) = l₁ ++ l₂.eraseP p := by
  first | exact eraseP_append_right_xax (l₁ := l₁) (h := h) | exact eraseP_append_right_xax | (apply eraseP_append_right_xax <;> assumption)

axiom head_eraseP_mem_xax {xs : List α} {p : α → Bool} (h) : (xs.eraseP p).head h ∈ xs
theorem head_eraseP_mem {xs : List α} {p : α → Bool} (h) : (xs.eraseP p).head h ∈ xs := by
  first | exact head_eraseP_mem_xax (xs := xs) (p := p) | exact head_eraseP_mem_xax | (apply head_eraseP_mem_xax <;> assumption)
-- @end

-- @problem gt_list_erase_L31
-- @category grind-tests-list
-- @uses gtpre_list_erase_L31
-- @lemmas Sublist.getLast_mem
-- @note grind tests v4.37.0-rc1 tests/elab/grind_list_erase.lean:31
{xs : List α} {p : α → Bool} (h) : (xs.eraseP p).getLast h ∈ xs
-- @end

-- @preamble gtpre_list_perm_L21
open List


variable [BEq α] [LawfulBEq α]
-- @end

-- @problem gt_list_perm_L21
-- @category grind-tests-list
-- @uses gtpre_list_perm_L21
-- @note grind tests v4.37.0-rc1 tests/elab/grind_list_perm.lean:21
(x y : α) (l : List α) :
    List.insert x (List.insert y l) ~ List.insert y (List.insert x l)
-- @end

-- @preamble gtpre_list_sublist_L6
open List


variable {α} {l₁ l₂ l₃ l₄ l₅ : List α}
-- @end

-- @problem gt_list_sublist_L6
-- @category grind-tests-defs
-- @uses gtpre_list_sublist_L6
-- @note grind tests v4.37.0-rc1 tests/elab/grind_list_sublist.lean:6
: l₂ ++ l₄ ⊆ l₁ ++ l₂ ++ l₃ ++ l₄ ++ l₅
-- @end

-- @problem gt_list_sublist_L39
-- @category grind-tests-defs
-- @uses gtpre_list_sublist_L6
-- @lemmas IsInfix
-- @note grind tests v4.37.0-rc1 tests/elab/grind_list_sublist.lean:39
(h : replicate (n + 1) 37 <:+: xs) : n ≤ 2 * xs.count 37
-- @end

-- @preamble gtpre_local_hyps_L21
axiom t_xax : 0 = 0
theorem t : 0 = 0 := by
  first | exact t_xax  | exact t_xax | (apply t_xax <;> assumption)
-- @end

-- @problem gt_local_hyps_L21
-- @category grind-tests-defs
-- @uses gtpre_local_hyps_L21
-- @lemmas t
-- @note grind tests v4.37.0-rc1 tests/elab/grind_local_hyps.lean:21
: 0 = 0
-- @end

-- @preamble gtpre_lookahead_L6
reset_grind_attrs%


attribute [grind] List.eq_nil_of_length_eq_zero
-- @end

-- @problem gt_lookahead_L6
-- @category grind-tests-list
-- @uses gtpre_lookahead_L6
-- @lemmas List.eq_nil_of_length_eq_zero
-- @note grind tests v4.37.0-rc1 tests/elab/grind_lookahead.lean:6
(as : List α) (h : as.length < 2) (h : as.length ≠ 1) (f : List α → Nat) :
    f as = f []
-- @end

-- @problem gt_match_cond_congr_L10
-- @category grind-tests-euf
-- @note grind tests v4.37.0-rc1 tests/elab/grind_match_cond_congr.lean:10
(x n : Nat)
    : 0 < match x with
          | 0  => 1
          | _ => x + n
-- @end

-- @preamble gtpre_match_cond_contra_L8
section -- TODO: remove after we fix congr_eq

def f : List Nat → List Nat → Nat
  | _, 1 :: _ :: _ => 1
  | _, _ :: _ => 2
  | _, _  => 0
-- @end

-- @problem gt_match_cond_contra_L8
-- @category grind-tests-list
-- @uses gtpre_match_cond_contra_L8
-- @lemmas f.eq_def
-- @note grind tests v4.37.0-rc1 tests/elab/grind_match_cond_contra.lean:8
: z = a :: as → y = z → f x y > 0
-- @end

-- @preamble gtpre_match_cond_split_L3
section -- TODO: remove after we fix congr_eq
-- @end

-- @problem gt_match_cond_split_L3
-- @category grind-tests-defs
-- @uses gtpre_match_cond_split_L3
-- @note grind tests v4.37.0-rc1 tests/elab/grind_match_cond_split.lean:3
(x n : Nat)
    : 0 < match x with
          | 0  => 1
          | _ => x + n
-- @end

-- @problem gt_natCast_L2
-- @category grind-tests-arith
-- @note grind tests v4.37.0-rc1 tests/elab/grind_natCast.lean:2
(x : Nat) : x ≥ (0 : Int)
-- @end

-- @problem gt_natCast_issue_L2
-- @category grind-tests-arith
-- @note grind tests v4.37.0-rc1 tests/elab/grind_natCast_issue.lean:2
(n : Int) (n0 : ¬0 ≤ n) (a : Nat) : n ≠ (a : Int)
-- @end

-- @problem gt_nat_sub_encoding_L10
-- @category grind-tests-arith
-- @note grind tests v4.37.0-rc1 tests/elab/grind_nat_sub_encoding.lean:10
(k m : Nat) (c : Nat → Nat)
    (hk₀ : k ≤ m)
    (h₅₀ : ∀ (a b : Nat), c a - c b = (a - b) * (a + b + 1))
    (x : Nat) : c k ≤ c (m + x)
-- @end

-- @problem gt_neg_zero_L8
-- @category grind-tests-arith
-- @note grind tests v4.37.0-rc1 tests/elab/grind_neg_zero.lean:8
(f : Int → Int) : f (-((0 : Nat) : Int)) = f 0
-- @end

-- @problem gt_neg_zero_L12
-- @category grind-tests-arith
-- @note grind tests v4.37.0-rc1 tests/elab/grind_neg_zero.lean:12
(f : Int → Int) (h : f (-0) ≠ f 0) : False
-- @end

-- @preamble gtpre_nested_mdata_L46
def WithTop (α : Type u) := Option α


namespace WithTop


variable {α : Type u}


@[coe] def some : α → WithTop α := Option.some


instance : Coe α (WithTop α) := ⟨some⟩


instance : NatCast (WithTop Nat) where
  natCast n := some n


end WithTop


class Nat.AtLeastTwo (n : Nat) : Prop where
  prop : n ≥ 2


instance Nat.instAtLeastTwo : Nat.AtLeastTwo (n + 2) where
  prop := Nat.le_add_left 2 n


instance instOfNatAtLeastTwo {R : Type u} [NatCast R] (n : Nat) [Nat.AtLeastTwo n] : OfNat R n where
  ofNat := n


axiom Nat.cast_ofNat_xax {R : Type u} {n : Nat} [NatCast R] [Nat.AtLeastTwo n] :
    (Nat.cast (no_index (OfNat.ofNat n)) : R) = no_index (OfNat.ofNat n)
@[simp, norm_cast]
theorem Nat.cast_ofNat {R : Type u} {n : Nat} [NatCast R] [Nat.AtLeastTwo n] :
    (Nat.cast (no_index (OfNat.ofNat n)) : R) = no_index (OfNat.ofNat n) := by
  first | exact Nat.cast_ofNat_xax (R := R) (n := n) | exact Nat.cast_ofNat_xax | (apply Nat.cast_ofNat_xax <;> assumption)

variable {Foo : WithTop Nat → Prop} {Bar : Prop}
-- @end

-- @problem gt_nested_mdata_L46
-- @category grind-tests-defs
-- @uses gtpre_nested_mdata_L46
-- @note grind tests v4.37.0-rc1 tests/elab/grind_nested_mdata.lean:46
(foo_imp_bar : ∀ x, Foo x → Bar) (h : Foo 2) : Bar
-- @end

-- @preamble gtpre_nonforall_params_L8
opaque f : Nat → Nat

axiom le_f (a : Nat) : a ≤ f a
-- @end

-- @problem gt_nonforall_params_L8
-- @category grind-tests-defs
-- @uses gtpre_nonforall_params_L8
-- @lemmas (le_f a)
-- @note grind tests v4.37.0-rc1 tests/elab/grind_nonforall_params.lean:8
(a : Nat) : a ≤ f a
-- @end

-- @problem gt_nonlinear_occ_issue_L15
-- @category grind-tests-arith
-- @note grind tests v4.37.0-rc1 tests/elab/grind_nonlinear_occ_issue.lean:15
{a : Nat} (ha : 1 ≤ a) : a = 1 ∨ a = 2 ∨ 3 ≤ a
-- @end

-- @preamble gtpre_norm_L7
opaque f : Nat → Nat

opaque g : Nat → Nat


@[grind norm] axiom fax : f x = x + 2

@[grind norm ←] axiom fg : f x = g x
-- @end

-- @problem gt_norm_L7
-- @category grind-tests-defs
-- @uses gtpre_norm_L7
-- @lemmas fax, fg
-- @note grind tests v4.37.0-rc1 tests/elab/grind_norm.lean:7
: f x ≥ 2
-- @end

-- @problem gt_omega_examples_L2
-- @category grind-tests-arith
-- @note grind tests v4.37.0-rc1 tests/elab/grind_omega_examples.lean:2
{x y : Nat} (_ : x + y > 10) (_ : x < 5) (_ : y < 5) : False
-- @end

-- @problem gt_omega_examples_L23
-- @category grind-tests-arith
-- @note grind tests v4.37.0-rc1 tests/elab/grind_omega_examples.lean:23
(ε : Int) (_ : ε > 0) : (ε - 2 ≤ ε / 3 + ε / 2 + ε / 2) ∧ (ε / 3 + ε / 4 + ε / 5 ≤ ε)
-- @end

-- @preamble gtpre_option_L67
section

variable [BEq α] {o₁ o₂ o₃ o₄ o₅ : Option α}


end


open Option


axiom toList_toArray_xax {o : Option α} : o.toArray.toList = o.toList
theorem toList_toArray {o : Option α} : o.toArray.toList = o.toList := by
  first | exact toList_toArray_xax (o := o) | exact toList_toArray_xax | (apply toList_toArray_xax <;> assumption)

axiom toArray_toList_xax {o : Option α} : o.toList.toArray = o.toArray
theorem toArray_toList {o : Option α} : o.toList.toArray = o.toArray := by
  first | exact toArray_toList_xax (o := o) | exact toArray_toList_xax | (apply toArray_toList_xax <;> assumption)

axiom size_toArray_eq_one_iff_xax {o : Option α} :
    o.toArray.size = 1 ↔ o.isSome
theorem size_toArray_eq_one_iff {o : Option α} :
    o.toArray.size = 1 ↔ o.isSome := by
  first | exact size_toArray_eq_one_iff_xax (o := o) | exact size_toArray_eq_one_iff_xax | (apply size_toArray_eq_one_iff_xax <;> assumption)

axiom size_toArray_choice_eq_one_xax [Nonempty α] : (choice α).toArray.size = 1
theorem size_toArray_choice_eq_one [Nonempty α] : (choice α).toArray.size = 1 := by
  first | exact size_toArray_choice_eq_one_xax  | exact size_toArray_choice_eq_one_xax | (apply size_toArray_choice_eq_one_xax <;> assumption)
-- @end

-- @problem gt_option_L67
-- @category grind-tests-list
-- @uses gtpre_option_L67
-- @note grind tests v4.37.0-rc1 tests/elab/grind_option.lean:67
{o : Option α} :
    o.toList.length = 1 ↔ o.isSome
-- @end

-- @preamble gtpre_option_L80
section

variable [BEq α] {o₁ o₂ o₃ o₄ o₅ : Option α}


end


open Option


axiom toList_toArray_xax {o : Option α} : o.toArray.toList = o.toList
theorem toList_toArray {o : Option α} : o.toArray.toList = o.toList := by
  first | exact toList_toArray_xax (o := o) | exact toList_toArray_xax | (apply toList_toArray_xax <;> assumption)

axiom toArray_toList_xax {o : Option α} : o.toList.toArray = o.toArray
theorem toArray_toList {o : Option α} : o.toList.toArray = o.toArray := by
  first | exact toArray_toList_xax (o := o) | exact toArray_toList_xax | (apply toArray_toList_xax <;> assumption)

axiom size_toArray_eq_one_iff_xax {o : Option α} :
    o.toArray.size = 1 ↔ o.isSome
theorem size_toArray_eq_one_iff {o : Option α} :
    o.toArray.size = 1 ↔ o.isSome := by
  first | exact size_toArray_eq_one_iff_xax (o := o) | exact size_toArray_eq_one_iff_xax | (apply size_toArray_eq_one_iff_xax <;> assumption)

axiom size_toArray_choice_eq_one_xax [Nonempty α] : (choice α).toArray.size = 1
theorem size_toArray_choice_eq_one [Nonempty α] : (choice α).toArray.size = 1 := by
  first | exact size_toArray_choice_eq_one_xax  | exact size_toArray_choice_eq_one_xax | (apply size_toArray_choice_eq_one_xax <;> assumption)

axiom length_toList_eq_one_iff_xax {o : Option α} :
    o.toList.length = 1 ↔ o.isSome
theorem length_toList_eq_one_iff {o : Option α} :
    o.toList.length = 1 ↔ o.isSome := by
  first | exact length_toList_eq_one_iff_xax (o := o) | exact length_toList_eq_one_iff_xax | (apply length_toList_eq_one_iff_xax <;> assumption)

axiom length_toList_choice_eq_one_xax [Nonempty α] : (choice α).toList.length = 1
theorem length_toList_choice_eq_one [Nonempty α] : (choice α).toList.length = 1 := by
  first | exact length_toList_choice_eq_one_xax  | exact length_toList_choice_eq_one_xax | (apply length_toList_choice_eq_one_xax <;> assumption)
-- @end

-- @problem gt_option_L80
-- @category grind-tests-defs
-- @uses gtpre_option_L80
-- @note grind tests v4.37.0-rc1 tests/elab/grind_option.lean:80
: (guard p a).or (guard q a) = guard (fun x => p x || q x) a
-- @end

-- @problem gt_overapplied_ite_L2
-- @category grind-tests-euf
-- @note grind tests v4.37.0-rc1 tests/elab/grind_overapplied_ite.lean:2
: (if (!false) = true then id else id) false = false
-- @end

-- @preamble gtpre_palindromes_L21
section -- TODO: remove after we fix congr_eq

reset_grind_attrs%


attribute [grind cases] Or


inductive Palindrome : List α → Prop where
  | nil      : Palindrome []
  | single   : (a : α) → Palindrome [a]
  | sandwich : (a : α) → Palindrome as → Palindrome ([a] ++ as ++ [a])


attribute [grind] Palindrome

attribute [grind =] List.cons_append List.nil_append List.reverse_cons List.reverse_append List.reverse_nil List.append_cancel_right_eq List.reverse_reverse


axiom palindrome_reverse_xax (h : Palindrome as) : Palindrome as.reverse
theorem palindrome_reverse (h : Palindrome as) : Palindrome as.reverse := by
  first | exact palindrome_reverse_xax (h := h) | exact palindrome_reverse_xax | (apply palindrome_reverse_xax <;> assumption)

axiom reverse_eq_of_palindrome_xax (h : Palindrome as) : as.reverse = as
theorem reverse_eq_of_palindrome (h : Palindrome as) : as.reverse = as := by
  first | exact reverse_eq_of_palindrome_xax (h := h) | exact reverse_eq_of_palindrome_xax | (apply reverse_eq_of_palindrome_xax <;> assumption)
-- @end

-- @problem gt_palindromes_L21
-- @category grind-tests-defs
-- @uses gtpre_palindromes_L21
-- @lemmas reverse_eq_of_palindrome, Palindrome, List.cons_append, List.nil_append, List.reverse_cons, List.reverse_append, List.reverse_nil, List.append_cancel_right_eq, List.reverse_reverse
-- @note grind tests v4.37.0-rc1 tests/elab/grind_palindromes.lean:21
(h : Palindrome as) : Palindrome as.reverse
-- @end

-- @preamble gtpre_pre_L122
abbrev f (a : α) := a

section

attribute [local grind cases eager] Or


end


def g (i : Nat) (j : Nat) (_ : i > j := by omega) := i + j


structure Point where
  x : Nat
  y : Int


def h (a : α) := a
-- @end

-- @problem gt_pre_L122
-- @category grind-tests-defs
-- @uses gtpre_pre_L122
-- @note grind tests v4.37.0-rc1 tests/elab/grind_pre.lean:122
(p : Prop) (a b c : Nat) : p → a = 0 → a = b → h a = h c → a = c ∧ c = a → a = b ∧ b = a → a = c
-- @end

-- @preamble gtpre_prod_L7
open Prod


axiom swap_swap_xax : ∀ x : α × β, swap (swap x) = x
theorem swap_swap : ∀ x : α × β, swap (swap x) = x := by
  first | exact swap_swap_xax  | exact swap_swap_xax | (apply swap_swap_xax <;> assumption)
-- @end

-- @problem gt_prod_L7
-- @category grind-tests-defs
-- @uses gtpre_prod_L7
-- @note grind tests v4.37.0-rc1 tests/elab/grind_prod.lean:7
{p : α × β} : (swap p).1 = p.2
-- @end

-- @preamble gtpre_product_eta_and_split_L24
def α : Type := Unit × Unit


def p (_ : α) : Prop := False
-- @end

-- @problem gt_product_eta_and_split_L24
-- @category grind-tests-defs
-- @uses gtpre_product_eta_and_split_L24
-- @lemmas p
-- @note grind tests v4.37.0-rc1 tests/elab/grind_product_eta_and_split.lean:24
: p c → False
-- @end

-- @preamble gtpre_prop_arrow_L6
opaque f (a : Array Bool) (i : Nat) (h : i < a.size) : Bool
-- @end

-- @problem gt_prop_arrow_L6
-- @category grind-tests-defs
-- @uses gtpre_prop_arrow_L6
-- @note grind tests v4.37.0-rc1 tests/elab/grind_prop_arrow.lean:6
: (p ∨ ∀ h : i < a.size, f a i h) → (hb : i < b.size) → a = b → ¬p → f b i hb
-- @end

-- @preamble gtpre_split_arith_imp_L18
reset_grind_attrs%

attribute [grind] Vector.getElem_swap_of_ne
-- @end

-- @problem gt_split_arith_imp_L18
-- @category grind-tests-defs
-- @uses gtpre_split_arith_imp_L18
-- @lemmas Vector.getElem_swap_of_ne
-- @note grind tests v4.37.0-rc1 tests/elab/grind_split_arith_imp.lean:18
(p : Nat → Prop) (h : p j) (h' : ∀ i, i < j → p i) : ∀ i, i < j + 1 → p i
-- @end

-- @preamble gtpre_split_data_L10
inductive C where
  | a | b | c


def f : C → Nat
  | .a => 2
  | .b => 3
  | .c => 4
-- @end

-- @problem gt_split_data_L10
-- @category grind-tests-defs
-- @uses gtpre_split_data_L10
-- @lemmas f
-- @note grind tests v4.37.0-rc1 tests/elab/grind_split_data.lean:10
: f .a > 1
-- @end

-- @preamble gtpre_split_forall_imp_L48
def Imp (a b : Prop) : Prop := a → b

axiom Imp_eq_xax (a b : Prop) : Imp a b = (a → b)
@[grind norm] theorem Imp_eq (a b : Prop) : Imp a b = (a → b) := by
  first | exact Imp_eq_xax (a := a) (b := b) | exact Imp_eq_xax | (apply Imp_eq_xax <;> assumption)
-- @end

-- @problem gt_split_forall_imp_L48
-- @category grind-tests-defs
-- @uses gtpre_split_forall_imp_L48
-- @lemmas Imp_eq
-- @note grind tests v4.37.0-rc1 tests/elab/grind_split_forall_imp.lean:48
(p : Nat → Prop) (q r : Prop) (h₁ : r ∨ ((∀ x, p x) → q)) (h₂ : (∃ x, ¬ p x) → q)
    (h₃ : ¬ r) : q
-- @end

-- @preamble gtpre_subtype_forall_L11
set_option warn.sorry false


abbrev Root := {n : Nat // n > 0}

variable (P Q : Nat → Prop)
-- @end

-- @problem gt_subtype_forall_L11
-- @category grind-tests-defs
-- @uses gtpre_subtype_forall_L11
-- @note grind tests v4.37.0-rc1 tests/elab/grind_subtype_forall.lean:11
(h : ∀ α : Root, P α.val ∧ Q α.val) : ∀ α : Root, P α.val
-- @end

-- @preamble gtpre_subtype_forall_L36
set_option warn.sorry false


abbrev Root := {n : Nat // n > 0}

variable (P Q : Nat → Prop)


set_option backward.grind.normalizer false
-- @end

-- @problem gt_subtype_forall_L36
-- @category grind-tests-defs
-- @uses gtpre_subtype_forall_L36
-- @note grind tests v4.37.0-rc1 tests/elab/grind_subtype_forall.lean:36
(h : ∃ n, n > 0 ∧ P n) : ∃ α : Root, P α.val
-- @end

-- @preamble gtpre_subtype_forall_defeq_L37
def img (R : α → α → Prop) (a : α) : α → Prop := fun b => R a b

def diag (R : α → α → Prop) (a b : α) : Prop := R a b

def mem (s : α → Prop) (a : α) : Prop := s a
-- @end

-- @problem gt_subtype_forall_defeq_L37
-- @category grind-tests-defs
-- @uses gtpre_subtype_forall_defeq_L37
-- @note grind tests v4.37.0-rc1 tests/elab/grind_subtype_forall_defeq.lean:37
(f : {n : Nat // 0 < n} → β) (q : β → Prop)
    (h : ∀ x : {n : Nat // 0 < n}, q (f x)) (hn : 1 ≤ n) : q (f ⟨n, hn⟩)
-- @end

-- @preamble gtpre_sym_arith_mdata_L19
set_option backward.grind.normalizer false


inductive Vec (α : Type u) : Nat → Type u
  | nil : Vec α 0
  | cons : α → Vec α n → Vec α (n+1)


def h (v w : Vec α n) : Nat :=
  match v, w with
  | _, .cons _ (.cons _ _) => 20
  | .nil, _ => 30
  | _, _    => 40
-- @end

-- @problem gt_sym_arith_mdata_L19
-- @category grind-tests-arith
-- @uses gtpre_sym_arith_mdata_L19
-- @lemmas h.eq_def
-- @note grind tests v4.37.0-rc1 tests/elab/grind_sym_arith_mdata.lean:19
(a b : Vec α n) : h a b > 0
-- @end

-- @preamble gtpre_sym_nat_sub_L131
set_option warn.sorry false


set_option backward.grind.normalizer false
-- @end

-- @problem gt_sym_nat_sub_L131
-- @category grind-tests-arith
-- @uses gtpre_sym_nat_sub_L131
-- @note grind tests v4.37.0-rc1 tests/elab/grind_sym_nat_sub.lean:131
(n m : Nat) (p : Prop → Prop) (h : p (m ≤ n + 1 - 1)) : p (m ≤ n)
-- @end

-- @problem gt_t1_L2
-- @category grind-tests-list
-- @note grind tests v4.37.0-rc1 tests/elab/grind_t1.lean:2
(a b : List Nat) : a = [] → b = [2] → a = b → False
-- @end

-- @preamble gtpre_t1_L71
inductive Foo (α : Type) : Nat → Type where
  | a (v : α) : Foo α 0
  | b (n : α) (m : Nat) (v : Vector Nat m) : Foo α (2*m)


structure Boo (α : Type) where
  a : α
  b : α
  c : α


def ex (a b c d : Nat) (f : Nat → Boo Nat) : (f d).2 ≠ a → f d = ⟨b, c, v₂⟩ → c = a → False := by
  grind
-- @end

-- @problem gt_t1_L71
-- @category grind-tests-defs
-- @uses gtpre_t1_L71
-- @note grind tests v4.37.0-rc1 tests/elab/grind_t1.lean:71
(a b c : Nat) (f : Nat → Nat) : { a := f b, c, b := 4 : Boo Nat }.1 ≠ f a → f b = f c → a = c → False
-- @end

-- @preamble gtpre_t1_L455
inductive Foo (α : Type) : Nat → Type where
  | a (v : α) : Foo α 0
  | b (n : α) (m : Nat) (v : Vector Nat m) : Foo α (2*m)


structure Boo (α : Type) where
  a : α
  b : α
  c : α


def ex (a b c d : Nat) (f : Nat → Boo Nat) : (f d).2 ≠ a → f d = ⟨b, c, v₂⟩ → c = a → False := by
  grind


namespace dite_propagator_test


opaque R : Nat → Nat → Prop

opaque f (a : Nat) (b : Nat) (_ : R a b) : Nat

opaque g (a : Nat) (b : Nat) (_ : ¬ R a b) : Nat

open Classical


end dite_propagator_test


attribute [grind ext] List.ext_getElem?


@[ext, grind ext] structure S where
  a : Nat
  b : Bool


attribute [grind ext] S.ext -- enable extensionality using S.ext


def foo [BEq α] (a b : α) :=
  match a == b with
  | true => 1
  | false => 0


axiom getElem_concat_length_xax {l : List α} {a : α} {i : Nat} (h : i = l.length) (w) :
    (l ++ [a])[i]'w = a
@[simp] theorem getElem_concat_length {l : List α} {a : α} {i : Nat} (h : i = l.length) (w) :
    (l ++ [a])[i]'w = a := by
  first | exact getElem_concat_length_xax (l := l) (a := a) (i := i) (h := h) | exact getElem_concat_length_xax | (apply getElem_concat_length_xax <;> assumption)

opaque p : (i : Nat) → i ≠ 10 → Prop
-- @end

-- @problem gt_t1_L455
-- @category grind-tests-defs
-- @uses gtpre_t1_L455
-- @note grind tests v4.37.0-rc1 tests/elab/grind_t1.lean:455
(h : ∀ i, (∀ h : i ≠ 10, p i h) ∨ (¬i > 0)) : p 5 (by decide)
-- @end

