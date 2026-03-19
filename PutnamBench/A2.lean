/-
  PutnamBench verification: A2
  Bridge: PB uses (a,b) = solution iff ...; local proves the conjunction directly.
  The local `IsLeast` uses `>=` while PB uses `<=` (reversed); we convert.
-/
import putnam_2025_a2

set_option linter.style.setOption false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option linter.unusedVariables false

namespace PutnamBench

open Real Set

noncomputable abbrev putnam_2025_a2_solution : ℝ × ℝ := (1 / π, 4 / π ^ 2)

-- The local theorem's IsLeast set uses `>=`, PB uses `<=`. Convert between them.
private lemma ge_set_eq_le_set :
    {b : ℝ | ∀ x ∈ Icc 0 π, b * x * (π - x) ≥ sin x} =
    {b : ℝ | ∀ x ∈ Icc 0 π, sin x ≤ b * x * (π - x)} := by
  ext b; constructor <;> intro h x hx <;> [exact ge_iff_le.mp (h x hx); exact ge_iff_le.mpr (h x hx)]

theorem putnam_2025_a2 (a b : ℝ) :
    ((a, b) = putnam_2025_a2_solution) ↔
    (IsGreatest {a' : ℝ | ∀ x ∈ Icc 0 π, a' * x * (π - x) ≤ sin x} a ∧
     IsLeast {b' : ℝ | ∀ x ∈ Icc 0 π, sin x ≤ b' * x * (π - x)} b) := by
  have h := _root_.putnam_2025_a2
  -- Convert IsLeast from >= to <=
  have hb_local : IsLeast {b' : ℝ | ∀ x ∈ Icc 0 π, sin x ≤ b' * x * (π - x)} (4 / π ^ 2) := by
    rw [← ge_set_eq_le_set]; exact h.2
  constructor
  · rintro ⟨rfl, rfl⟩
    exact ⟨h.1, hb_local⟩
  · intro ⟨ha, hb⟩
    have ha_eq : a = 1 / π := le_antisymm (h.1.2 ha.1) (ha.2 h.1.1)
    have hb_eq : b = 4 / π ^ 2 := le_antisymm (hb.2 hb_local.1) (hb_local.2 hb.1)
    exact Prod.ext ha_eq hb_eq

end PutnamBench
