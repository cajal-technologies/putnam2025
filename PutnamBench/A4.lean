/-
  PutnamBench verification: A4
  The local proof establishes IsLeast for the set of k such that
  k > 0 and there exist commuting-iff-adjacent matrices of size k.
  Bridge: direct re-export since our encoding matches PutnamBench.
-/
import putnam_2025_a4

namespace PutnamBench

open Set

noncomputable abbrev putnam_2025_a4_solution : ℕ := 3

theorem putnam_2025_a4 :
    IsLeast {k : ℕ | k > 0 ∧ ∃ A : Fin 2025 → Matrix (Fin k) (Fin k) ℝ,
      ∀ i j, A i * A j = A j * A i ↔ |(i : ℤ) - (j : ℤ)| ∈ ({0, 1, 2024} : Set ℤ)}
    putnam_2025_a4_solution :=
  _root_.putnam_2025_a4

end PutnamBench
