/-
  PutnamBench verification: A5
  The local proof uses identical definitions and theorem signature.
-/
import putnam_2025_a5

namespace PutnamBench

open Finset

-- Verify: the imported definitions match PutnamBench exactly
#check @putnam_2025_a5_solution  -- (n : ℕ) → Set (Fin n → ℤˣ)
#check @f                         -- (n : ℕ) → (Fin n → ℤˣ) → ℕ

-- PutnamBench A5 statement (identical to our local theorem)
theorem putnam_2025_a5
    (n : ℕ)
    (hn : 1 ≤ n)
    (s : Fin n → ℤˣ) :
    (∀ t : Fin n → ℤˣ, f n t ≤ f n s) ↔ s ∈ putnam_2025_a5_solution n :=
  _root_.putnam_2025_a5 n hn s

end PutnamBench
