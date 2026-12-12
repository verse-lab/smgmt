import Smgmt
/-! Regression test for the instances at cvc5's purification skolems (`Tests/Purify.lean`):
before, cvc5 proved this in ~40 ms but all its instances that mention the `if`s of sequences
were dropped, and the replay ran out of the time budget (20 s). Standalone repro of a VC of a
mutual-exclusion protocol over message channels modelled as sequences (from a private benchmark;
identifiers renamed): the goal our `smt` got from Veil, with the Veil-only binders dropped. -/

set_option linter.unusedVariables false

namespace SmgmtTests.PurifySeq

inductive Kind | k1 | k2 | k3
  deriving DecidableEq

structure Msg where
  kind : Kind
  val : Int

theorem seq_if_instances :
∀ (S : Type) [S_dec : DecidableEq S] (n m : Int)
  (seqEmpty : S) (seqLen : S → Int) (seqAt : S → Int → Msg)
  (seqAppend : S → Msg → S) (seqTail : S → S)
  (f : Int → Int) (g : Int → Int → Int) (b : Int → Int → Bool) (ch : Int → Int → S)
  (c : Int → Bool),
  (OfNat.ofNat 0 ≤ n ∧
      OfNat.ofNat 0 ≤ m ∧
        (∀ (s : S), OfNat.ofNat 0 ≤ seqLen s) ∧
          seqLen seqEmpty = OfNat.ofNat 0 ∧
            (∀ (s t : S),
                seqLen s = seqLen t →
                  (∀ (i : Int), OfNat.ofNat 1 ≤ i → i ≤ seqLen s → seqAt s i = seqAt t i) →
                    s = t) ∧
              (∀ (s : S) (x : Msg),
                  seqLen (seqAppend s x) = seqLen s + OfNat.ofNat 1) ∧
                (∀ (s : S) (x : Msg) (i : Int),
                    OfNat.ofNat 1 ≤ i →
                      i ≤ seqLen s → seqAt (seqAppend s x) i = seqAt s i) ∧
                  (∀ (s : S) (x : Msg),
                      seqAt (seqAppend s x) (seqLen s + OfNat.ofNat 1) = x) ∧
                    (∀ (s : S),
                        OfNat.ofNat 0 < seqLen s →
                          seqLen (seqTail s) = seqLen s - OfNat.ofNat 1) ∧
                      ∀ (s : S) (i : Int),
                        OfNat.ofNat 1 ≤ i →
                          i < seqLen s →
                            seqAt (seqTail s) i = seqAt s (i + OfNat.ofNat 1)) →
    ((∀ (p q : Int), c p = Bool.true ∧ c q = Bool.true → p = q) ∧
        (∀ (p q : Int),
            OfNat.ofNat 1 ≤ p ∧ p ≤ n ∧ OfNat.ofNat 1 ≤ q ∧ q ≤ n →
              seqLen (ch p q) ≤ OfNat.ofNat 3) ∧
          (∀ (P : Int), OfNat.ofNat 1 ≤ f P) ∧
            (∀ (P Q : Int), P ≠ Q → g P Q < f P) ∧
              (∀ (P : Int), ch P P = seqEmpty) ∧
                (∀ (P : Int), c P = Bool.true → OfNat.ofNat 1 ≤ P ∧ P ≤ n) ∧
                  (∀ (P : Int), b P P = Bool.true → g P P ≠ OfNat.ofNat 0) ∧
                    (∀ (P Q : Int),
                        c P = Bool.true →
                          OfNat.ofNat 1 ≤ Q → Q ≤ n → b P Q = Bool.true) ∧
                      (∀ (P Q : Int),
                          c P = Bool.true →
                            OfNat.ofNat 1 ≤ Q →
                              Q ≤ n →
                                Q ≠ P →
                                  g P Q = OfNat.ofNat 0 ∨
                                    g P P < g P Q ∨ g P P = g P Q ∧ P < Q) ∧
                        (∀ (P Q : Int),
                            OfNat.ofNat 1 ≤ P →
                              P ≤ n →
                                OfNat.ofNat 1 ≤ Q →
                                  Q ≤ n →
                                    P ≠ Q → b P Q = Bool.true → g Q P = g P P) ∧
                          (∀ (P Q I : Int),
                              OfNat.ofNat 1 ≤ P →
                                P ≤ n →
                                  OfNat.ofNat 1 ≤ Q →
                                    Q ≤ n →
                                      P ≠ Q →
                                        OfNat.ofNat 1 ≤ I →
                                          I ≤ seqLen (ch P Q) →
                                            (seqAt (ch P Q) I).kind =
                                                Kind.k1 →
                                              (seqAt (ch P Q) I).val = g P P) ∧
                            (∀ (P Q I : Int),
                                OfNat.ofNat 1 ≤ P →
                                  P ≤ n →
                                    OfNat.ofNat 1 ≤ Q →
                                      Q ≤ n →
                                        P ≠ Q →
                                          OfNat.ofNat 1 ≤ I →
                                            I ≤ seqLen (ch P Q) →
                                              (seqAt (ch P Q) I).kind =
                                                  Kind.k1 →
                                                g P P ≠ OfNat.ofNat 0) ∧
                              (∀ (P Q I : Int),
                                  OfNat.ofNat 1 ≤ P →
                                    P ≤ n →
                                      OfNat.ofNat 1 ≤ Q →
                                        Q ≤ n →
                                          P ≠ Q →
                                            OfNat.ofNat 1 ≤ I →
                                              I ≤ seqLen (ch P Q) →
                                                (seqAt (ch P Q) I).kind =
                                                    Kind.k2 →
                                                  g P Q = g Q Q) ∧
                                (∀ (P Q I : Int),
                                    OfNat.ofNat 1 ≤ P →
                                      P ≤ n →
                                        OfNat.ofNat 1 ≤ Q →
                                          Q ≤ n →
                                            P ≠ Q →
                                              OfNat.ofNat 1 ≤ I →
                                                I ≤ seqLen (ch P Q) →
                                                  (seqAt (ch P Q) I).kind =
                                                      Kind.k2 →
                                                    g Q Q ≠ OfNat.ofNat 0) ∧
                                  (∀ (P Q I J : Int),
                                      OfNat.ofNat 1 ≤ P →
                                        P ≤ n →
                                          OfNat.ofNat 1 ≤ Q →
                                            Q ≤ n →
                                              P ≠ Q →
                                                OfNat.ofNat 1 ≤ I →
                                                  I ≤ seqLen (ch P Q) →
                                                    OfNat.ofNat 1 ≤ J →
                                                      J ≤ seqLen (ch P Q) →
                                                        (seqAt (ch P Q) I).kind =
                                                            Kind.k1 →
                                                          (seqAt (ch P Q) J).kind =
                                                              Kind.k1 →
                                                            I = J) ∧
                                    (∀ (P Q I J : Int),
                                        OfNat.ofNat 1 ≤ P →
                                          P ≤ n →
                                            OfNat.ofNat 1 ≤ Q →
                                              Q ≤ n →
                                                P ≠ Q →
                                                  OfNat.ofNat 1 ≤ I →
                                                    I ≤ seqLen (ch P Q) →
                                                      OfNat.ofNat 1 ≤ J →
                                                        J ≤ seqLen (ch P Q) →
                                                          (seqAt (ch P Q) I).kind =
                                                              Kind.k3 →
                                                            (seqAt (ch P Q) J).kind =
                                                                Kind.k3 →
                                                              I = J) ∧
                                      (∀ (P Q I J : Int),
                                          OfNat.ofNat 1 ≤ P →
                                            P ≤ n →
                                              OfNat.ofNat 1 ≤ Q →
                                                Q ≤ n →
                                                  P ≠ Q →
                                                    OfNat.ofNat 1 ≤ I →
                                                      I ≤ seqLen (ch P Q) →
                                                        OfNat.ofNat 1 ≤ J →
                                                          J ≤ seqLen (ch P Q) →
                                                            (seqAt (ch P Q) I).kind =
                                                                Kind.k2 →
                                                              (seqAt (ch P Q) J).kind =
                                                                  Kind.k2 →
                                                                I = J) ∧
                                        (∀ (P Q I J : Int),
                                            OfNat.ofNat 1 ≤ P →
                                              P ≤ n →
                                                OfNat.ofNat 1 ≤ Q →
                                                  Q ≤ n →
                                                    P ≠ Q →
                                                      OfNat.ofNat 1 ≤ I →
                                                        I ≤ seqLen (ch P Q) →
                                                          OfNat.ofNat 1 ≤ J →
                                                            J ≤ seqLen (ch P Q) →
                                                              (seqAt (ch P Q) I).kind =
                                                                  Kind.k3 →
                                                                (seqAt (ch P Q)
                                                                        J).kind =
                                                                    Kind.k1 →
                                                                  I < J) ∧
                                          (∀ (P Q I : Int),
                                              OfNat.ofNat 1 ≤ P →
                                                P ≤ n →
                                                  OfNat.ofNat 1 ≤ Q →
                                                    Q ≤ n →
                                                      P ≠ Q →
                                                        OfNat.ofNat 1 ≤ I →
                                                          I ≤ seqLen (ch P Q) →
                                                            (seqAt (ch P Q) I).kind =
                                                                Kind.k3 →
                                                              ¬b P Q = Bool.true) ∧
                                            (∀ (P Q I : Int),
                                                OfNat.ofNat 1 ≤ P →
                                                  P ≤ n →
                                                    OfNat.ofNat 1 ≤ Q →
                                                      Q ≤ n →
                                                        P ≠ Q →
                                                          OfNat.ofNat 1 ≤ I →
                                                            I ≤ seqLen (ch P Q) →
                                                              (seqAt (ch P Q) I).kind =
                                                                  Kind.k1 →
                                                                ¬b P Q = Bool.true) ∧
                                              (∀ (P Q J : Int),
                                                  OfNat.ofNat 1 ≤ P →
                                                    P ≤ n →
                                                      OfNat.ofNat 1 ≤ Q →
                                                        Q ≤ n →
                                                          P ≠ Q →
                                                            b P Q = Bool.true →
                                                              OfNat.ofNat 1 ≤ J →
                                                                J ≤ seqLen (ch Q P) →
                                                                  (seqAt (ch Q P)
                                                                        J).kind ≠
                                                                    Kind.k2) ∧
                                                (∀ (P Q I J : Int),
                                                    OfNat.ofNat 1 ≤ P →
                                                      P ≤ n →
                                                        OfNat.ofNat 1 ≤ Q →
                                                          Q ≤ n →
                                                            P ≠ Q →
                                                              OfNat.ofNat 1 ≤ I →
                                                                I ≤ seqLen (ch P Q) →
                                                                  (seqAt (ch P Q)
                                                                          I).kind =
                                                                      Kind.k3 →
                                                                    OfNat.ofNat 1 ≤ J →
                                                                      J ≤
                                                                          seqLen
                                                                            (ch Q P) →
                                                                        (seqAt (ch Q P)
                                                                              J).kind ≠
                                                                          Kind.k2) ∧
                                                  (∀ (P Q I J : Int),
                                                      OfNat.ofNat 1 ≤ P →
                                                        P ≤ n →
                                                          OfNat.ofNat 1 ≤ Q →
                                                            Q ≤ n →
                                                              P ≠ Q →
                                                                OfNat.ofNat 1 ≤ I →
                                                                  I ≤ seqLen (ch P Q) →
                                                                    (seqAt (ch P Q)
                                                                            I).kind =
                                                                        Kind.k1 →
                                                                      OfNat.ofNat 1 ≤ J →
                                                                        J ≤
                                                                            seqLen
                                                                              (ch Q P) →
                                                                          (seqAt (ch Q P)
                                                                                J).kind ≠
                                                                            Kind.k2) ∧
                                                    (∀ (P Q J : Int),
                                                        OfNat.ofNat 1 ≤ P →
                                                          P ≤ n →
                                                            OfNat.ofNat 1 ≤ Q →
                                                              Q ≤ n →
                                                                P ≠ Q →
                                                                  b P Q = Bool.true →
                                                                    OfNat.ofNat 1 ≤ J →
                                                                      J ≤
                                                                          seqLen
                                                                            (ch Q P) →
                                                                        (seqAt (ch Q P)
                                                                                J).kind =
                                                                            Kind.k1 →
                                                                          g P P <
                                                                            (seqAt
                                                                                (ch Q P)
                                                                                J).val) ∧
                                                      ∀ (P Q I J : Int),
                                                        OfNat.ofNat 1 ≤ P →
                                                          P ≤ n →
                                                            OfNat.ofNat 1 ≤ Q →
                                                              Q ≤ n →
                                                                P ≠ Q →
                                                                  OfNat.ofNat 1 ≤ I →
                                                                    I < J →
                                                                      J ≤
                                                                          seqLen
                                                                            (ch Q P) →
                                                                        (seqAt (ch Q P)
                                                                                I).kind =
                                                                            Kind.k2 →
                                                                          (seqAt (ch Q P)
                                                                                  J).kind =
                                                                              Kind.k1 →
                                                                            g P P <
                                                                              (seqAt
                                                                                  (ch Q P)
                                                                                  J).val) →
      ∀ (p : Int) (s0 : S),
        OfNat.ofNat 1 ≤ p →
          p ≤ n →
            ∀ (q : Int),
              OfNat.ofNat 1 ≤ q →
                q ≤ n →
                  ¬q = p →
                    ¬ch q p = seqEmpty →
                      (seqAt (ch q p) (OfNat.ofNat 1)).kind =
                          Kind.k1 →
                        ∀ (P Q I : Int),
                          OfNat.ofNat 1 ≤ P →
                            P ≤ n →
                              OfNat.ofNat 1 ≤ Q →
                                Q ≤ n →
                                  P ≠ Q →
                                    OfNat.ofNat 1 ≤ I →
                                      I ≤
                                          seqLen
                                            (if p = P ∧ q = Q then
                                              seqAppend
                                                (if q = p ∧ p = q then seqTail (ch q p)
                                                else ch p q)
                                                { kind := Kind.k2,
                                                  val := OfNat.ofNat 0 }
                                            else
                                              if q = P ∧ p = Q then seqTail (ch q p)
                                              else ch P Q) →
                                        (seqAt
                                                (if p = P ∧ q = Q then
                                                  seqAppend
                                                    (if q = p ∧ p = q then
                                                      seqTail (ch q p)
                                                    else ch p q)
                                                    { kind := Kind.k2,
                                                      val := OfNat.ofNat 0 }
                                                else
                                                  if q = P ∧ p = Q then seqTail (ch q p)
                                                  else ch P Q)
                                                I).kind =
                                            Kind.k1 →
                                          (if p = P ∧ q = P then
                                              (seqAt (ch q p) (OfNat.ofNat 1)).val
                                            else g P P) ≠
                                            OfNat.ofNat 0
 := by
  smt

end SmgmtTests.PurifySeq
