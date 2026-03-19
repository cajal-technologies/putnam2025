/-
  PutnamBench verification: A3
  The local proof defines the game model directly. The PutnamBench statement
  uses the same game model (State, Strategy, IsRollout, validNext).
  Bridge: direct re-export since our encoding matches PutnamBench.
-/
import putnam_2025_a3

namespace PutnamBench

-- Re-export with the same signature
theorem putnam_2025_a3 (n : ℕ) (hn : 1 ≤ n) :
    ∃ b : Strategy n, ∀ a : Strategy n,
      ∀ s : ℕ → State n, IsRollout a b s →
        ∃ k : ℕ, Even k ∧
          (∀ i < k, s (i + 1) ∈ (s i).validNext) ∧
          s (k + 1) ∉ (s k).validNext :=
  _root_.putnam_2025_a3 n hn

end PutnamBench
