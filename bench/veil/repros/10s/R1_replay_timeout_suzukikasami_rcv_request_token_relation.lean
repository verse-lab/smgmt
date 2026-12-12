import Smgmt
/-! R1 + replay timeouts: Veil Ivy_SuzukiKasami rcv_request_token_relation (WP). Prop-if goal; 33-41 instances dropped (skolems) per attempt, each 'grind only' (E-matching) stage hits smt.reconstructTimeout (10 s) 4-5 times: ~42-54 s to fail; standalone also exceeds maxHeartbeats 200000 at the end.
(goal of Veil discharger `rcv_request_token_relation_0_WP`) -/

set_option linter.unusedVariables false
open Classical

set_option smt.solverArgs "--finite-model-find --nl-ext-tplanes --enum-inst-interleave --cegqi-midpoint --simplification=none" in
set_option smt.timeout 10 in
theorem rcv_request_token_relation_0_WP
  (node : Type) [node_dec_eq : DecidableEq node] (seq_t : Type)
  [seq_t_dec_eq : DecidableEq seq_t] (n m : node) (r : seq_t)
  (th_init_node : node) (st_n_have_privilege st_n_requesting : node → Bool)
  (st_n_RN : node → node → seq_t) (st_n_token_seq : node → seq_t)
  (st_reqs : node → node → seq_t → Bool) (st_t_for : seq_t → node → Bool)
  (st_t_LN : seq_t → node → seq_t) (st_t_q : seq_t → node → Bool) (st_crit : node → Bool) :
True →
    ∀ [instNonempty_1 : Nonempty node] [instNonempty : Nonempty seq_t] (node_inhabited : node)
      (seq_t_inhabited : seq_t) (seq_le : seq_t → seq_t → Prop),
      (∀ (x : seq_t), seq_le x x) →
        (∀ (x y z : seq_t), seq_le x y → seq_le y z → seq_le x z) →
          (∀ (x y : seq_t), seq_le x y → seq_le y x → x = y) →
            (∀ (x y : seq_t), seq_le x y ∨ seq_le y x) →
              ∀ (seq_lt : seq_t → seq_t → Prop),
                (∀ (x y : seq_t), seq_lt x y ↔ seq_le x y ∧ x ≠ y) →
                  ∀ (seq_next : seq_t → seq_t → Prop),
                    (∀ (x y : seq_t),
                        seq_next x y ↔ seq_lt x y ∧ ∀ (z : seq_t), seq_lt x z → seq_le y z) →
                      ∀ (seq_zero : seq_t),
                        (∀ (x : seq_t), seq_le seq_zero x) →
                          ((∀ (N M : node), st_crit N = Bool.true ∧ st_crit M = Bool.true → N = M) ∧
                              (∀ (N M : node),
                                  st_n_have_privilege N = Bool.true ∧
                                      st_n_have_privilege M = Bool.true →
                                    N = M) ∧
                                (∀ (N : node),
                                    st_crit N = Bool.true →
                                      st_n_have_privilege N = Bool.true ∧
                                        st_n_requesting N = Bool.true) ∧
                                  (∀ (I : seq_t) (N M : node),
                                      st_t_for I N = Bool.true ∧ st_t_for I M = Bool.true → N = M) ∧
                                    (∀ (N : node),
                                        st_n_token_seq N ≠ seq_zero →
                                          st_t_for (st_n_token_seq N) N = Bool.true) ∧
                                      (∀ (N M : node),
                                          st_n_have_privilege N = Bool.true ∧ N ≠ M →
                                            seq_lt (st_n_token_seq M) (st_n_token_seq N)) ∧
                                        (∀ (N : node) (I : seq_t) (M : node),
                                            st_n_have_privilege N = Bool.true ∧
                                                st_t_for I M = Bool.true →
                                              seq_le I (st_n_token_seq N)) ∧
                                          (∀ (N M : node) (I : seq_t),
                                              st_reqs N M I = Bool.true → N ≠ M) ∧
                                            (∀ (I : seq_t) (N : node) (J : seq_t) (M : node),
                                                st_t_for I N = Bool.true ∧
                                                    seq_next J I ∧ st_t_for J M = Bool.true →
                                                  N ≠ M) ∧
                                              ∀ (I : seq_t) (N : node) (J : seq_t) (M : node),
                                                st_t_for I N = Bool.true ∧
                                                    st_t_for J M = Bool.true ∧ seq_lt I J →
                                                  seq_le I (st_n_token_seq N)) →
                            st_reqs n m r = Bool.true →
                              if
                                  st_n_have_privilege n = Bool.true ∧
                                    ¬st_n_requesting n = Bool.true ∧
                                      seq_next (st_t_LN (st_n_token_seq n) m)
                                        (if seq_le r (st_n_RN n m) then st_n_RN n m else r) then
                                ∀ (k : seq_t),
                                  seq_next (st_n_token_seq n) k →
                                    ∀ (I : seq_t) (N : node) (J : seq_t) (M : node),
                                      (¬(k = I ∧ m = N) → st_t_for I N = Bool.true) ∧
                                          (¬(k = J ∧ m = M) → st_t_for J M = Bool.true) ∧
                                            seq_lt I J →
                                        seq_le I (st_n_token_seq N)
                              else
                                ∀ (I : seq_t) (N : node) (J : seq_t) (M : node),
                                  st_t_for I N = Bool.true ∧ st_t_for J M = Bool.true ∧ seq_lt I J →
                                    seq_le I (st_n_token_seq N)
 := by
  intros
  smt
