/-
  PutnamBench verification: A6
  The local proof is in the Putnam2025A6 namespace.
  Bridge: open the namespace and re-export.
-/
import putnam_2025_a6

namespace PutnamBench

theorem putnam_2025_a6
    (b : ℕ → ℤ)
    (hb0 : b 0 = 0)
    (hb : ∀ n, b (n + 1) = 2 * b n ^ 2 + b n + 1) :
    ∀ k ≥ 1, padicValInt 2 (b (2 ^ (k + 1)) - 2 * b (2 ^ k)) = 2 * k + 2 :=
  Putnam2025A6.putnam_2025_a6 b hb0 hb

end PutnamBench
