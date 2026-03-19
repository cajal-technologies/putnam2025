/-
  PutnamBench verification: B1
  Bridge: PB hypothesis (∀ i j, same color) implies local hypothesis (0=1 ∧ 0=2)
-/
import putnam_2025_b1

namespace PutnamBench

open Affine EuclideanGeometry

theorem putnam_2025_b1
    (color : EuclideanSpace ℝ (Fin 2) → Bool)
    (h : ∀ (s : Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2),
      (∀ i j : Fin 3, color (s.points i) = color (s.points j)) →
      color s.circumcenter = color (s.points 0)) :
    ∃ c : Bool, ∀ P : EuclideanSpace ℝ (Fin 2), color P = c := by
  exact _root_.putnam_2025_b1 color (fun t h01 h02 => by
    have hall : ∀ i j : Fin 3, color (t.points i) = color (t.points j) := by
      intro i j
      fin_cases i <;> fin_cases j <;> simp_all
    exact (h t hall).symm)

end PutnamBench
