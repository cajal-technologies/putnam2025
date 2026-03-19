/-
  PutnamBench verification: B5
  The local proof uses identical theorem signature.
  Bridge: direct re-export.
-/
import putnam_2025_b5

namespace PutnamBench

open ZMod Finset

theorem putnam_2025_b5 (p : ℕ) [hp : Fact p.Prime] (hp3 : 3 < p) :
    (#{k : ZMod p | k ≠ 0 ∧ k ≠ -1 ∧ (k + 1)⁻¹.val < k⁻¹.val} : ℝ) > p / 4 - 1 :=
  _root_.putnam_2025_b5 p hp3

end PutnamBench
