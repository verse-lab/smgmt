import Smt
example (a b : Int) (h : a < b) : a + 1 ≤ b := by smt [h]
example (f : Int → Int) (a b : Int) (h : a = b) : f a = f b := by smt [h]
