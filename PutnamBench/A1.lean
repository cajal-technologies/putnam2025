/-
  PutnamBench verification: A1
  Bridge: PB hypotheses (positivity, coprimality, ratio recurrence) imply
  the local hypotheses (num/den encoding of the recurrence).
-/
import putnam_2025_a1
import Mathlib

set_option linter.style.setOption false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

namespace PutnamBench

-- Bridge lemma: if a/b = c/d as rationals with a,b,c,d > 0, gcd(a,b)=1, gcd(c,d)=1,
-- then a = c and b = d (all as naturals).
private lemma coprime_ratio_eq_nat
    (a b c d : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hab : Nat.Coprime a b) (hcd : Nat.Coprime c d)
    (h_eq : (a : ℚ) / b = (c : ℚ) / d) :
    a = c ∧ b = d := by
  have hb_ne : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have cross : a * d = c * b := by
    have h := h_eq; rw [div_eq_div_iff hb_ne hd_ne] at h; exact_mod_cast h
  -- From cross and gcd(a,b)=1: b | d
  have hb_dvd_d : b ∣ d := by
    have h1 : b ∣ a * d := ⟨c, by linarith⟩
    exact (hab.symm.dvd_of_dvd_mul_left h1)
  -- From cross and gcd(c,d)=1: d | b
  have hd_dvd_b : d ∣ b := by
    have h1 : d ∣ c * b := ⟨a, by linarith⟩
    exact (hcd.symm.dvd_of_dvd_mul_left h1)
  have hbd : b = d := Nat.dvd_antisymm hb_dvd_d hd_dvd_b
  have hac : a = c := by nlinarith
  exact ⟨hac, hbd⟩

-- The actual bridge: derive the num/den form from ratio equality + coprimality
private lemma ratio_to_num_den (m n : ℕ → ℕ)
    (hm_pos : ∀ k, 0 < m k) (hn_pos : ∀ k, 0 < n k)
    (h_coprime : ∀ k, 0 < k → Nat.Coprime (m k) (n k))
    (h_rec : ∀ k, (m (k + 1) : ℚ) / (n (k + 1) : ℚ) =
      (2 * (m k : ℚ) + 1) / (2 * (n k : ℚ) + 1))
    (k : ℕ) :
    (m (k + 1) : ℤ) = ((2 * ↑(m k) + 1 : ℚ) / (2 * ↑(n k) + 1 : ℚ)).num ∧
    (n (k + 1) : ℕ) = ((2 * ↑(m k) + 1 : ℚ) / (2 * ↑(n k) + 1 : ℚ)).den := by
  have heq := h_rec k
  have hm1 := hm_pos (k + 1)
  have hn1 := hn_pos (k + 1)
  have hcop := h_coprime (k + 1) (by omega)
  set q := (2 * (m k : ℚ) + 1) / (2 * (n k : ℚ) + 1)
  have hq_pos : 0 < q := by rw [← heq]; exact div_pos (by positivity) (by positivity)
  have hq_num_pos : 0 < q.num := Rat.num_pos.mpr hq_pos
  have hq_den_pos : 0 < q.den := Rat.den_pos q
  have hq_reduced := q.reduced  -- Nat.Coprime q.num.natAbs q.den
  -- m(k+1)/n(k+1) = q = q.num/q.den
  have h_frac_eq : (m (k + 1) : ℚ) / (n (k + 1) : ℚ) = (q.num : ℚ) / (q.den : ℚ) :=
    heq.trans (Rat.num_div_den q).symm
  -- Since q.num > 0, q.num.natAbs casts back to q.num
  have hnum_eq : (q.num.natAbs : ℤ) = q.num := Int.natAbs_of_nonneg (le_of_lt hq_num_pos)
  -- Convert h_frac_eq to use natAbs for the Nat-level coprime lemma
  have hna : q.num = (q.num.natAbs : ℤ) := (Int.natAbs_of_nonneg (le_of_lt hq_num_pos)).symm
  have h_cast : (q.num.natAbs : ℚ) = (q.num : ℚ) := by
    rw [Nat.cast_natAbs, abs_of_pos hq_num_pos]
  have h_frac_nat : (m (k + 1) : ℚ) / (n (k + 1) : ℚ) = (q.num.natAbs : ℚ) / (q.den : ℚ) := by
    rw [h_cast]; exact h_frac_eq
  have result := coprime_ratio_eq_nat (m (k + 1)) (n (k + 1)) q.num.natAbs q.den
    hm1 hn1 (by omega) hq_den_pos hcop hq_reduced h_frac_nat
  constructor
  · -- m(k+1) = q.num.natAbs as ℕ, so (m(k+1) : ℤ) = q.num
    have := result.1  -- m(k+1) = q.num.natAbs
    omega
  · exact result.2

theorem putnam_2025_a1
    (m n : ℕ → ℕ)
    (hm : ∀ k : ℕ, 0 < m k)
    (hn : ∀ k : ℕ, 0 < n k)
    (h_distinct : m 0 ≠ n 0)
    (h_coprime : ∀ k : ℕ, 0 < k → Nat.Coprime (m k) (n k))
    (h_recurrence : ∀ k : ℕ,
      (m (k + 1) : ℚ) / (n (k + 1) : ℚ) =
        (2 * (m k : ℚ) + 1) / (2 * (n k : ℚ) + 1)) :
    {k : ℕ | ¬Nat.Coprime (2 * m k + 1) (2 * n k + 1)}.Finite := by
  have h0 : m 0 > 0 ∧ n 0 > 0 ∧ m 0 ≠ n 0 := ⟨hm 0, hn 0, h_distinct⟩
  have bridge := ratio_to_num_den m n hm hn h_coprime h_recurrence
  have hm_nat : ∀ k,
      m (k + 1) = ((2 * ↑(m k) + 1 : ℚ) / (2 * ↑(n k) + 1 : ℚ)).num := by
    intro k; exact_mod_cast (bridge k).1
  have hn_nat : ∀ k,
      n (k + 1) = ((2 * ↑(m k) + 1 : ℚ) / (2 * ↑(n k) + 1 : ℚ)).den :=
    fun k => (bridge k).2
  exact _root_.putnam_2025_a1 m n h0 hm_nat hn_nat

end PutnamBench
