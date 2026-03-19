/-
  PutnamBench verification: B6
  The local proof uses PNat → PNat and IsGreatest.
  Bridge: direct re-export.
-/
import putnam_2025_b6

namespace PutnamBench

open Real

noncomputable abbrev putnam_2025_b6_solution : ℝ := 1 / 4

theorem putnam_2025_b6 :
    IsGreatest {r : Real | ∃ g : PNat → PNat, ∀ n : PNat,
      (g (n + 1) : Real) - (g n : Real) ≥ (g (g n) : Real) ^ r}
    putnam_2025_b6_solution :=
  _root_.putnam_2025_b6

end PutnamBench
