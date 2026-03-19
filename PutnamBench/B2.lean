/-
  PutnamBench verification: B2
  The local proof uses identical theorem signature with let-bindings.
  Bridge: direct re-export.
-/
import putnam_2025_b2

namespace PutnamBench

open Set Real MeasureTheory

theorem putnam_2025_b2 (f : ℝ → ℝ)
    (hf : ∀ x ∈ Icc 0 1, 0 ≤ f x)
    (hfm : StrictMono f)
    (hfc : Continuous f) :
    let R : Set (ℝ × ℝ) :=
      { x | 0 ≤ x.1 ∧ x.1 ≤ 1 ∧ 0 ≤ x.2 ∧ x.2 ≤ f x.1 }
    let x₁ : ℝ := ⨍ x in R, x.1
    let R' : Set (ℝ × ℝ × ℝ) :=
      { x' | ∃ x ∈ R, ∃ θ : ℝ,
        x'.1 = x.1 ∧ x'.2.1 = x.2 * cos θ ∧
        x'.2.2 = x.2 * sin θ }
    let x₂ : ℝ := ⨍ x' in R', x'.1
    x₁ < x₂ :=
  _root_.putnam_2025_b2 f hf hfm hfc

end PutnamBench
