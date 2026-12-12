/-
Benchmark problem suite for `smt` (ours) vs. `grind` vs. lean-smt.

This file is NOT compiled directly; `bench/run.py` parses it and generates one Lean file per
(problem, tool). Marker format (every marker is a line comment starting with `-- @`):

  -- @preamble NAME          start of a shared definition block (Lean commands, copied verbatim)
  -- @uses A, B              (inside a preamble) other preambles it depends on
  -- @end                    end of the block

  -- @problem ID             start of a problem; ID is [A-Za-z0-9_]+
  -- @category CAT           lia | euf | list | rec | optprod | hard
  -- @uses A, B              preambles the statement needs (transitively closed)
  -- @defs f, g              definitions whose equations are hints (given in EVERY mode)
  -- @lemmas L1, L2          library lemmas a tool without a lemma DB needs (only in --mode hints)
  -- @note TEXT              free text (e.g. "expected timeout")
  <statement lines>         binders and type, WITHOUT `theorem`/`example` and WITHOUT `:=`
  -- @proof                  (optional) a manual tactic proof follows, for problems `grind` fails on
  <tactic lines>            indented tactic block (checked by `run.py --elab-check`)
  -- @end

The generated declaration is `theorem bench_<ID> <statement> := by <tactic>`.
All statements are true: each is proved by `grind [hints]` (run.py --tools grind) or by its
manual `@proof` (run.py --elab-check) under v4.37.0-rc1; all elaborate under v4.36.0 as well.
-/

-- ===================================================================== preambles

-- @preamble bsum
def bsum : List Int → Int
  | [] => 0
  | x :: xs => x + bsum xs
-- @end

-- @preamble bcount
def bcount (p : Int → Bool) : List Int → Nat
  | [] => 0
  | x :: xs => (if p x then 1 else 0) + bcount p xs
-- @end

-- @preamble binsert
def binsert (a : Int) : List Int → List Int
  | [] => [a]
  | y :: ys => if a ≤ y then a :: y :: ys else y :: binsert a ys
-- @end

-- @preamble bdbl
def bdbl : List Int → List Int
  | [] => []
  | x :: xs => (2 * x) :: bdbl xs
-- @end

-- @preamble bapp
def bapp : List Int → List Int → List Int
  | [], ys => ys
  | x :: xs, ys => x :: bapp xs ys
-- @end

-- @preamble blen
def blen : List Int → Nat
  | [] => 0
  | _ :: xs => blen xs + 1
-- @end

-- @preamble bmax
def bmax : List Nat → Nat
  | [] => 0
  | x :: xs => max x (bmax xs)
-- @end

-- @preamble blookup
def blookup (k : Nat) : List (Nat × Int) → Option Int
  | [] => none
  | (k', v) :: rest => if k = k' then some v else blookup k rest
-- @end

-- @preamble ballge
/-- `ballge a xs`: `a` is a lower bound of every element of `xs`. -/
def ballge (a : Int) : List Int → Bool
  | [] => true
  | y :: ys => decide (a ≤ y) && ballge a ys
-- @end

-- ===================================================================== (i) LIA / Nat

-- @problem lia_tsub_cancel
-- @category lia
(x y : Nat) (h : x ≤ y) : y - x + x = y
-- @end

-- @problem lia_tsub_assoc
-- @category lia
(a b c : Nat) : a - b - c = a - (b + c)
-- @end

-- @problem lia_minmax
-- @category lia
(a b c : Nat) (h1 : a ≤ c) (h2 : b ≤ c) : max a b ≤ c ∧ min a b ≤ max a b
-- @end

-- @problem lia_bsearch_mid
-- @category lia
(lo hi : Nat) (h : lo < hi) : lo ≤ (lo + hi) / 2 ∧ (lo + hi) / 2 < hi
-- @end

-- @problem lia_bsearch_mid_safe
-- @category lia
(lo hi : Nat) (h : lo + 1 < hi) : lo < lo + (hi - lo) / 2 ∧ lo + (hi - lo) / 2 < hi
-- @end

-- @problem lia_bsearch_variant
-- @category lia
(lo hi mid : Nat) (h : lo < hi) (hm : mid = (lo + hi) / 2) :
    hi - (mid + 1) < hi - lo ∧ mid - lo < hi - lo
-- @end

-- @problem lia_index_bound
-- @category lia
(i n k : Nat) (h : i < n) (hk : k ≤ i) : i - k < n ∧ n - 1 - i < n
-- @end

-- @problem lia_counter_step
-- @category lia
(i n s : Nat) (hinv : s = 2 * i ∧ i ≤ n) (hc : i < n) : s + 2 = 2 * (i + 1) ∧ i + 1 ≤ n
-- @end

-- @problem lia_counter_exit
-- @category lia
(i n s : Nat) (hinv : s = 2 * i ∧ i ≤ n) (hc : ¬ i < n) : s = 2 * n
-- @end

-- @problem lia_int_emod
-- @category lia
(x : Int) : 0 ≤ x % 4 ∧ x % 4 < 4 ∧ x = 4 * (x / 4) + x % 4
-- @end

-- ===================================================================== (ii) EUF + arithmetic

-- @problem euf_nonneg
-- @category euf
(f : Int → Int) (hf : ∀ x, f x ≥ 0) (a : Int) : f a + f (a + 1) ≥ 0
-- @end

-- @problem euf_mono
-- @category euf
(f : Int → Int) (hmono : ∀ x y, x ≤ y → f x ≤ f y) (a b : Int) (h : a < b) : f a ≤ f (b - 1)
-- @proof
  exact hmono a (b - 1) (by omega)
-- @end

-- @problem euf_inflate_twice
-- @category euf
(f : Nat → Nat) (hinc : ∀ x, f x ≥ x + 1) (a : Nat) : f (f a) ≥ a + 2
-- @end

-- @problem euf_frame
-- @category euf
(mem mem' : Nat → Int) (p : Nat) (v : Int) (hw : mem' p = v)
    (hframe : ∀ q, q ≠ p → mem' q = mem q) (q : Nat) (hq : q < p) :
    mem' q = mem q ∧ mem' p = v
-- @end

-- @problem euf_frame_two_writes
-- @category euf
(m0 m1 m2 : Nat → Int) (a b : Nat) (x y : Int)
    (h1 : ∀ q, q ≠ a → m1 q = m0 q) (h1a : m1 a = x)
    (h2 : ∀ q, q ≠ b → m2 q = m1 q) (h2b : m2 b = y) (hab : a ≠ b) (c : Nat) (hc : c ≠ a ∧ c ≠ b) :
    m2 a = x ∧ m2 b = y ∧ m2 c = m0 c
-- @end

-- @problem euf_inj
-- @category euf
(f : Int → Int) (hinj : ∀ x y, f x = f y → x = y) (a b : Int) (h : f (a + 1) = f (b + 1)) : a = b
-- @end

-- @problem euf_bounded_array
-- @category euf
(g : Nat → Nat) (hg : ∀ i, i < 10 → g i < 100) (i : Nat) (hi : i < 5) : g i + g (i + 5) < 200
-- @end

-- @problem euf_sorted_prefix
-- @category euf
(a : Nat → Int) (n : Nat) (hsorted : ∀ i j, i ≤ j → j < n → a i ≤ a j) (lo hi : Nat)
    (h : lo < hi) (hhi : hi < n) (k : Int) (hk : a ((lo + hi) / 2) < k) :
    ∀ j, j ≤ (lo + hi) / 2 → a j < k
-- @end

-- @problem euf_left_inverse
-- @category euf
(f g : Int → Int) (hfg : ∀ x, f (g x) = x) (a b : Int) (h : g a = g b) : a = b
-- @end

-- @problem euf_exists_hyp
-- @category euf
(f : Int → Int) (h : ∃ x, f x = 0) (hf : ∀ x, f x = 0 → x = 3) : f 3 = 0
-- @end

-- ===================================================================== (iii) List VCs

-- @problem list_len_append
-- @category list
-- @lemmas List.length_append
(xs ys : List Int) : (xs ++ ys).length = ys.length + xs.length
-- @end

-- @problem list_len_rev_append
-- @category list
-- @lemmas List.length_reverse, List.length_append
(xs ys : List Int) : (xs ++ ys).reverse.length = xs.length + ys.length
-- @end

-- @problem list_rev_append
-- @category list
-- @lemmas List.reverse_append
(xs ys : List Nat) : (xs ++ ys).reverse = ys.reverse ++ xs.reverse
-- @end

-- @problem list_map_len
-- @category list
-- @lemmas List.length_map
(f : Int → Int) (xs : List Int) (n : Nat) (h : xs.length = n) : (xs.map f).length = n
-- @end

-- @problem list_mem_map
-- @category list
-- @lemmas List.mem_map_of_mem
(f : Int → Int) (x : Int) (xs : List Int) (h : x ∈ xs) : f x ∈ xs.map f
-- @end

-- @problem list_map_append_len
-- @category list
-- @lemmas List.map_append, List.length_append, List.length_map
(f : Int → Int) (xs ys : List Int) : ((xs ++ ys).map f).length = xs.length + ys.length
-- @end

-- @problem list_mem_rev_append
-- @category list
-- @lemmas List.mem_reverse, List.mem_append
(x : Int) (xs ys : List Int) (h : x ∈ xs) : x ∈ (ys ++ xs).reverse
-- @end

-- @problem list_replicate_snoc
-- @category list
-- @lemmas List.length_append, List.length_replicate, List.length_cons, List.length_nil
(n : Nat) (x : Int) : (List.replicate n x ++ [x]).length = n + 1
-- @end

-- @problem list_filter_bound
-- @category list
-- @lemmas List.length_filter_le, List.length_append
(p : Int → Bool) (xs ys : List Int) (i : Nat) (h : i < (xs.filter p).length) :
    i < (xs ++ ys).length
-- @end

-- @problem list_take_drop
-- @category list
-- @lemmas List.take_append_drop, List.length_append, List.length_take, List.length_drop
(n : Nat) (xs : List Int) : (xs.take n).length + (xs.drop n).length = xs.length
-- @end

-- @problem list_set_len
-- @category list
-- @lemmas List.length_set, List.length_append
(xs ys : List Int) (i : Nat) (v : Int) (h : i < xs.length) : i < (xs.set i v ++ ys).length
-- @end

-- ===================================================================== (iv) recursive functions, induction steps

-- @problem rec_sum_append_step
-- @category rec
-- @uses bsum
-- @defs bsum
-- @lemmas List.cons_append
(x : Int) (xs ys : List Int) (ih : bsum (xs ++ ys) = bsum xs + bsum ys) :
    bsum ((x :: xs) ++ ys) = bsum (x :: xs) + bsum ys
-- @end

-- @problem rec_count_le_len_step
-- @category rec
-- @uses bcount
-- @defs bcount
-- @lemmas List.length_cons
(p : Int → Bool) (x : Int) (xs : List Int) (ih : bcount p xs ≤ xs.length) :
    bcount p (x :: xs) ≤ (x :: xs).length
-- @end

-- @problem rec_count_filter_step
-- @category rec
-- @uses bcount
-- @defs bcount
-- @lemmas List.filter_cons, List.length_cons
(p : Int → Bool) (x : Int) (xs : List Int) (ih : bcount p xs = (xs.filter p).length) :
    bcount p (x :: xs) = ((x :: xs).filter p).length
-- @end

-- @problem rec_insert_len_step
-- @category rec
-- @uses binsert
-- @defs binsert
-- @lemmas List.length_cons
(a y : Int) (ys : List Int) (ih : (binsert a ys).length = ys.length + 1) :
    (binsert a (y :: ys)).length = (y :: ys).length + 1
-- @end

-- @problem rec_insert_mem_step
-- @category rec
-- @uses binsert
-- @defs binsert
-- @lemmas List.mem_cons
(a y : Int) (ys : List Int) (ih : a ∈ binsert a ys) : a ∈ binsert a (y :: ys)
-- @end

-- @problem rec_insert_sum_step
-- @category rec
-- @uses bsum, binsert
-- @defs bsum, binsert
(a y : Int) (ys : List Int) (ih : bsum (binsert a ys) = a + bsum ys) :
    bsum (binsert a (y :: ys)) = a + bsum (y :: ys)
-- @end

-- @problem rec_sum_rev_step
-- @category rec
-- @uses bsum
-- @defs bsum
-- @lemmas List.reverse_cons
(hsa : ∀ as bs : List Int, bsum (as ++ bs) = bsum as + bsum bs)
    (x : Int) (xs : List Int) (ih : bsum xs.reverse = bsum xs) :
    bsum (x :: xs).reverse = bsum (x :: xs)
-- @proof
  simp only [List.reverse_cons, hsa, ih, bsum]; omega
-- @end

-- @problem rec_dbl_sum_step
-- @category rec
-- @uses bsum, bdbl
-- @defs bsum, bdbl
(x : Int) (xs : List Int) (ih : bsum (bdbl xs) = 2 * bsum xs) :
    bsum (bdbl (x :: xs)) = 2 * bsum (x :: xs)
-- @end

-- @problem rec_app_len_step
-- @category rec
-- @uses bapp, blen
-- @defs bapp, blen
(x : Int) (xs ys : List Int) (ih : blen (bapp xs ys) = blen xs + blen ys) :
    blen (bapp (x :: xs) ys) = blen (x :: xs) + blen ys
-- @end

-- @problem rec_max_ub_step
-- @category rec
-- @uses bmax
-- @defs bmax
-- @lemmas List.mem_cons
(x : Nat) (xs : List Nat) (ih : ∀ y, y ∈ xs → y ≤ bmax xs) :
    ∀ y, y ∈ x :: xs → y ≤ bmax (x :: xs)
-- @end

-- @problem rec_insert_lb_step
-- @category rec
-- @uses binsert, ballge
-- @defs binsert, ballge
(b a y : Int) (ys : List Int) (hba : b ≤ a)
    (ih : ballge b ys = true → ballge b (binsert a ys) = true) :
    ballge b (y :: ys) = true → ballge b (binsert a (y :: ys)) = true
-- @end

-- ===================================================================== (v) Option / Prod

-- @problem opt_getD_some
-- @category optprod
-- @lemmas Option.getD_some
(o : Option Int) (h : o = some 5) : o.getD 0 = 5
-- @end

-- @problem opt_map_some
-- @category optprod
-- @lemmas Option.map_some
(f : Int → Int) (x : Int) (o : Option Int) (h : o = some x) : o.map f = some (f x)
-- @end

-- @problem opt_some_inj
-- @category optprod
-- @lemmas Option.some_inj
(a b : Int) (h : some a = some b) : a + 1 = b + 1
-- @end

-- @problem opt_bind_some
-- @category optprod
-- @lemmas Option.bind_some
(o : Option Int) (f : Int → Option Int) (x : Int) (h : o = some x) (hf : f x = some (x + 1)) :
    o.bind f = some (x + 1)
-- @end

-- @problem prod_proj
-- @category optprod
(p : Int × Int) (h : p.1 = 3) (h2 : p.2 = 4) : p.1 + p.2 = 7 ∧ (p.2, p.1).1 = 4
-- @end

-- @problem prod_swap_swap
-- @category optprod
-- @lemmas Prod.swap_swap
(p : Int × Nat) (q : Int × Nat) (h : p.swap = q.swap) : p = q
-- @end

-- @problem opt_lookup_hit
-- @category optprod
-- @uses blookup
-- @defs blookup
(k : Nat) (v : Int) (m : List (Nat × Int)) : blookup k ((k, v) :: m) = some v
-- @end

-- @problem opt_lookup_miss
-- @category optprod
-- @uses blookup
-- @defs blookup
(k k' : Nat) (v : Int) (m : List (Nat × Int)) (h : k ≠ k') (hm : blookup k m = none) :
    blookup k ((k', v) :: m) = none
-- @end

-- ===================================================================== (vi) harder / many instances / timeouts

-- @problem hard_chain5
-- @category hard
-- @note needs 5 chained instances of the quantified hypothesis
(f : Nat → Nat) (h : ∀ x, f (x + 1) ≥ f x + 1) : f 5 ≥ f 0 + 5
-- @end

-- @problem hard_max_assoc
-- @category hard
-- @note pure case splitting
(a b c d : Int) : max (max a b) (max c d) = max a (max b (max c d)) ∧ min a (max b c) ≤ max a b
-- @end

-- @problem hard_list_chain4
-- @category hard
-- @lemmas List.length_reverse, List.length_append, List.length_map, List.length_cons
(f : Int → Int) (x : Int) (xs ys zs : List Int) :
    (((x :: xs) ++ ys ++ zs).reverse.map f).length = zs.length + ys.length + xs.length + 1
-- @end

-- @problem hard_sorted_chain
-- @category hard
-- @note 3 chained instances, ground terms not present in goal
(a : Nat → Int) (n : Nat) (hn : 4 ≤ n) (h : ∀ i, i + 1 < n → a i ≤ a (i + 1)) : a 0 ≤ a 3
-- @end

-- @problem hard_rev_inj
-- @category hard
-- @lemmas List.reverse_reverse
(xs ys : List Int) (h : xs.reverse = ys.reverse) : xs = ys
-- @end

-- @problem hard_frame_three
-- @category hard
(m0 m1 m2 m3 : Nat → Int) (a b c : Nat)
    (h1 : ∀ q, q ≠ a → m1 q = m0 q) (h2 : ∀ q, q ≠ b → m2 q = m1 q)
    (h3 : ∀ q, q ≠ c → m3 q = m2 q) (h1a : m1 a = 1) (h2b : m2 b = 2) (h3c : m3 c = 3)
    (hab : a < b) (hbc : b < c) (d : Nat) (hd : c < d) :
    m3 a + m3 b + m3 c = 6 ∧ m3 d = m0 d
-- @end

-- @problem hard_nonlinear
-- @category hard
-- @note nonlinear arithmetic; expected fail/timeout
(x y : Nat) (h : x * y = 6) (hx : 1 < x) (hy : 1 < y) (hxy : x ≤ y) : x + y = 5
-- @proof
  have hx3 : x < 3 := by
    apply Nat.lt_of_not_le
    intro h3
    have : 3 * 3 ≤ x * y := Nat.mul_le_mul h3 (Nat.le_trans h3 hxy)
    omega
  obtain rfl : x = 2 := by omega
  omega
-- @end

-- @problem hard_needs_induction
-- @category hard
-- @note true but needs induction; expected fail/timeout (MBQI/E-matching may loop)
(f : Nat → Nat) (h0 : f 0 = 0) (hs : ∀ n, f (n + 1) = f n + 2) (n : Nat) : f n = 2 * n
-- @proof
  induction n with
  | zero => simp [h0]
  | succ k ih => rw [hs, ih]; omega
-- @end

-- @problem hard_pigeonhole
-- @category hard
-- @note injective Nat → {0,1,2}; no ground terms to instantiate; expected fail/timeout
(f : Nat → Nat) (hf : ∀ x, f x < 3) (hinj : ∀ x y, f x = f y → x = y) : False
-- @proof
  have h0 := hf 0; have h1 := hf 1; have h2 := hf 2; have h3 := hf 3
  have e01 : f 0 ≠ f 1 := fun h => by have := hinj _ _ h; omega
  have e02 : f 0 ≠ f 2 := fun h => by have := hinj _ _ h; omega
  have e03 : f 0 ≠ f 3 := fun h => by have := hinj _ _ h; omega
  have e12 : f 1 ≠ f 2 := fun h => by have := hinj _ _ h; omega
  have e13 : f 1 ≠ f 3 := fun h => by have := hinj _ _ h; omega
  have e23 : f 2 ≠ f 3 := fun h => by have := hinj _ _ h; omega
  omega
-- @end

-- @problem hard_square_parity
-- @category hard
-- @note nonlinear mod; expected fail/timeout
(n : Nat) : (n * n) % 2 = n % 2
-- @proof
  rw [Nat.mul_mod]; rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
-- @end

-- @problem hard_ringbuf_mod
-- @category hard
-- @note mod by a variable (nonlinear)
(head tail n : Nat) (hn : 0 < n) (hh : head < n) (ht : tail < n) :
    (head + 1) % n < n ∧ (tail + n - head) % n < n
-- @proof
  exact ⟨Nat.mod_lt _ hn, Nat.mod_lt _ hn⟩
-- @end
