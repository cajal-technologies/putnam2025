/-
  PutnamBench verification: B4
  The local proof defines MatrixProp, totalSum, nonzeroCount.
  Bridge: direct re-export using those definitions.
-/
import putnam_2025_b4

namespace PutnamBench

theorem putnam_2025_b4 (n : ℕ) (hn : 2 ≤ n) (A : ℕ → ℕ → ℕ) (h : MatrixProp n A) :
    3 * totalSum n A ≤ (n + 2) * nonzeroCount n A :=
  _root_.putnam_2025_b4 n hn A h

end PutnamBench
