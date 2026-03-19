/-
  PutnamBench verification: B3
  The local proof uses identical theorem signature.
  Bridge: direct re-export.
-/
import putnam_2025_b3

namespace PutnamBench

theorem putnam_2025_b3 (S : Set ℕ)
    (hS : S.Nonempty)
    (h0 : ∀ n ∈ S, 0 < n)
    (h : ∀ n ∈ S, ∀ d : ℕ, 0 < d → d ∣ 2025 ^ n - 15 ^ n → d ∈ S)
    (n : ℕ)
    (hn : 0 < n) :
    n ∈ S :=
  _root_.putnam_2025_b3 S hS h0 h n hn

end PutnamBench
