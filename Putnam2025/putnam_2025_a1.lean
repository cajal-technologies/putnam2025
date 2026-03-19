import Mathlib

set_option linter.unusedVariables false
set_option linter.style.longLine false

def gcd_k (m n : ℕ → ℕ) (k : ℕ) : ℕ := Nat.gcd (2 * m k + 1) (2 * n k + 1)

def delta (m n : ℕ → ℕ) (k : ℕ) : ℕ := (m k).dist (n k)

lemma combined_props (m n : ℕ → ℕ)
  (h0 : m 0 > 0 ∧ n 0 > 0 ∧ m 0 ≠ n 0)
  (hm : ∀ k : ℕ, m (k + 1) = ((2 * m k + 1) / (2 * n k + 1) : ℚ).num)
  (hn : ∀ k : ℕ, n (k + 1) = ((2 * m k + 1) / (2 * n k + 1) : ℚ).den)
  (k : ℕ) : m k > 0 ∧ n k > 0 ∧ m k ≠ n k := by
  induction k with
  | zero => exact h0
  | succ k ih =>
    obtain ⟨hm_pos, hn_pos, hne⟩ := ih
    have q_pos : ((2 * m k + 1) / (2 * n k + 1) : ℚ) > 0 := by positivity
    refine ⟨?_, ?_, ?_⟩
    · have : (m (k + 1) : ℤ) = _ := hm k
      have hnum : 0 < ((2 * m k + 1) / (2 * n k + 1) : ℚ).num := Rat.num_pos.mpr q_pos
      omega
    · rw [hn k]; exact Rat.den_pos _
    · intro h_eq
      have h1 : ((2 * m k + 1) / (2 * n k + 1) : ℚ).num = ((2 * m k + 1) / (2 * n k + 1) : ℚ).den := by
        calc _ = (m (k + 1) : ℤ) := (hm k).symm
             _ = (n (k + 1) : ℤ) := by rw [h_eq]
             _ = _ := by exact_mod_cast hn k
      have h2 : ((2 * m k + 1) / (2 * n k + 1) : ℚ) = 1 := by
        rw [← Rat.num_div_den ((2 * m k + 1) / (2 * n k + 1) : ℚ), h1]
        exact div_self (by exact_mod_cast (Rat.den_pos _).ne')
      have : (2 * m k + 1 : ℚ) = (2 * n k + 1 : ℚ) := by
        have h_ne : (2 * n k + 1 : ℚ) ≠ 0 := by positivity
        exact (div_eq_one_iff_eq h_ne).mp h2
      norm_cast at this
      omega

lemma m_pos (m n : ℕ → ℕ)
  (h0 : m 0 > 0 ∧ n 0 > 0 ∧ m 0 ≠ n 0)
  (hm : ∀ k : ℕ, m (k + 1) = ((2 * m k + 1) / (2 * n k + 1) : ℚ).num)
  (hn : ∀ k : ℕ, n (k + 1) = ((2 * m k + 1) / (2 * n k + 1) : ℚ).den) :
  ∀ k : ℕ, m k > 0 := fun k => (combined_props m n h0 hm hn k).1

lemma n_pos (m n : ℕ → ℕ)
  (h0 : m 0 > 0 ∧ n 0 > 0 ∧ m 0 ≠ n 0)
  (hm : ∀ k : ℕ, m (k + 1) = ((2 * m k + 1) / (2 * n k + 1) : ℚ).num)
  (hn : ∀ k : ℕ, n (k + 1) = ((2 * m k + 1) / (2 * n k + 1) : ℚ).den) :
  ∀ k : ℕ, n k > 0 := fun k => (combined_props m n h0 hm hn k).2.1

lemma m_ne_n (m n : ℕ → ℕ)
  (h0 : m 0 > 0 ∧ n 0 > 0 ∧ m 0 ≠ n 0)
  (hm : ∀ k : ℕ, m (k + 1) = ((2 * m k + 1) / (2 * n k + 1) : ℚ).num)
  (hn : ∀ k : ℕ, n (k + 1) = ((2 * m k + 1) / (2 * n k + 1) : ℚ).den) :
  ∀ k : ℕ, m k ≠ n k := fun k => (combined_props m n h0 hm hn k).2.2

lemma recurrence_with_gcd (m n : ℕ → ℕ)
  (h0 : m 0 > 0 ∧ n 0 > 0 ∧ m 0 ≠ n 0)
  (hm : ∀ k : ℕ, m (k + 1) = ((2 * m k + 1) / (2 * n k + 1) : ℚ).num)
  (hn : ∀ k : ℕ, n (k + 1) = ((2 * m k + 1) / (2 * n k + 1) : ℚ).den)
  (k : ℕ) :
  m (k + 1) = (2 * m k + 1) / gcd_k m n k ∧ 
  n (k + 1) = (2 * n k + 1) / gcd_k m n k := by
  set a := (2 * m k + 1 : ℕ)
  set b := (2 * n k + 1 : ℕ)
  set g := gcd_k m n k
  have hb_pos : 0 < b := by omega
  have h_num : ((a : ℚ) / (b : ℚ)).num = (a / g : ℤ) := by
    conv_lhs => arg 1; rw [show (a : ℚ) = (a : ℤ) by norm_cast]; rw [show (b : ℚ) = (b : ℤ) by norm_cast]
    rw [← Rat.divInt_eq_div, Rat.divInt_ofNat, mkRat]; simp [hb_pos.ne', Rat.num_normalize]; rfl
  have h_den : ((a : ℚ) / (b : ℚ)).den = b / g := by
    conv_lhs => arg 1; rw [show (a : ℚ) = (a : ℤ) by norm_cast]; rw [show (b : ℚ) = (b : ℤ) by norm_cast]
    rw [← Rat.divInt_eq_div, Rat.divInt_ofNat, mkRat]; simp [hb_pos.ne', Rat.den_normalize]; rfl
  constructor
  · have : (m (k + 1) : ℤ) = ((a : ℚ) / (b : ℚ)).num := by rw [hm k]; norm_cast
    omega
  · calc n (k + 1) = ((a : ℚ) / (b : ℚ)).den := by rw [hn k]; norm_cast
      _ = b / g := h_den

lemma delta_recurrence (m n : ℕ → ℕ)
  (h0 : m 0 > 0 ∧ n 0 > 0 ∧ m 0 ≠ n 0)
  (hm : ∀ k : ℕ, m (k + 1) = ((2 * m k + 1) / (2 * n k + 1) : ℚ).num)
  (hn : ∀ k : ℕ, n (k + 1) = ((2 * m k + 1) / (2 * n k + 1) : ℚ).den)
  (k : ℕ) :
  delta m n (k + 1) * gcd_k m n k = 2 * delta m n k := by
  set A := 2 * m k + 1
  set B := 2 * n k + 1
  set g := gcd_k m n k
  obtain ⟨hm_next, hn_next⟩ := recurrence_with_gcd m n h0 hm hn k
  have hA_dvd : g ∣ A := Nat.gcd_dvd_left A B
  have hB_dvd : g ∣ B := Nat.gcd_dvd_right A B
  unfold delta
  rw [hm_next, hn_next]
  calc ((A / g).dist (B / g)) * g = g * ((A / g).dist (B / g)) := mul_comm _ _
    _ = (g * (A / g)).dist (g * (B / g)) := by rw [Nat.dist_mul_left]
    _ = A.dist B := by rw [Nat.mul_div_cancel' hA_dvd, Nat.mul_div_cancel' hB_dvd]
    _ = (2 * m k).dist (2 * n k) := by rw [Nat.dist_add_add_right]
    _ = 2 * (m k).dist (n k) := by rw [Nat.dist_mul_left, mul_comm]

def prod_gcd (m n : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => prod_gcd m n k * gcd_k m n k

lemma prod_gcd_mul_delta_eq (m n : ℕ → ℕ)
  (h0 : m 0 > 0 ∧ n 0 > 0 ∧ m 0 ≠ n 0)
  (hm : ∀ k : ℕ, m (k + 1) = ((2 * m k + 1) / (2 * n k + 1) : ℚ).num)
  (hn : ∀ k : ℕ, n (k + 1) = ((2 * m k + 1) / (2 * n k + 1) : ℚ).den)
  (k : ℕ) :
  prod_gcd m n k * delta m n k = delta m n 0 * 2^k := by
  induction k with
  | zero => simp [prod_gcd]
  | succ k ih =>
    rw [prod_gcd]
    have h_rec := delta_recurrence m n h0 hm hn k
    calc (prod_gcd m n k * gcd_k m n k) * delta m n (k + 1)
        = prod_gcd m n k * (delta m n (k + 1) * gcd_k m n k) := by ring
      _ = prod_gcd m n k * (2 * delta m n k) := by rw [h_rec]
      _ = 2 * (prod_gcd m n k * delta m n k) := by ring
      _ = 2 * (delta m n 0 * 2^k) := by rw [ih]
      _ = delta m n 0 * 2^(k+1) := by ring

lemma prod_gcd_divides (m n : ℕ → ℕ)
  (h0 : m 0 > 0 ∧ n 0 > 0 ∧ m 0 ≠ n 0)
  (hm : ∀ k : ℕ, m (k + 1) = ((2 * m k + 1) / (2 * n k + 1) : ℚ).num)
  (hn : ∀ k : ℕ, n (k + 1) = ((2 * m k + 1) / (2 * n k + 1) : ℚ).den)
  (k : ℕ) :
  prod_gcd m n k ∣ delta m n 0 * 2^k := by
  have h_eq := prod_gcd_mul_delta_eq m n h0 hm hn k
  use delta m n k
  exact h_eq.symm

lemma gcd_k_odd (m n : ℕ → ℕ)
  (h0 : m 0 > 0 ∧ n 0 > 0 ∧ m 0 ≠ n 0)
  (hm : ∀ k : ℕ, m (k + 1) = ((2 * m k + 1) / (2 * n k + 1) : ℚ).num)
  (hn : ∀ k : ℕ, n (k + 1) = ((2 * m k + 1) / (2 * n k + 1) : ℚ).den)
  (k : ℕ) :
  Odd (gcd_k m n k) := by
  by_contra h_not_odd
  obtain ⟨j, hj⟩ := Nat.not_odd_iff_even.mp h_not_odd
  obtain ⟨c, hc⟩ : gcd_k m n k ∣ 2 * m k + 1 := Nat.gcd_dvd_left _ _
  have : 2 * m k + 1 = 2 * (j * c) := by rw [hc, hj]; ring
  omega

lemma prod_gcd_odd (m n : ℕ → ℕ)
  (h0 : m 0 > 0 ∧ n 0 > 0 ∧ m 0 ≠ n 0)
  (hm : ∀ k : ℕ, m (k + 1) = ((2 * m k + 1) / (2 * n k + 1) : ℚ).num)
  (hn : ∀ k : ℕ, n (k + 1) = ((2 * m k + 1) / (2 * n k + 1) : ℚ).den)
  (k : ℕ) :
  Odd (prod_gcd m n k) := by
  induction k with
  | zero => rw [prod_gcd]; norm_num
  | succ k ih => rw [prod_gcd]; exact ih.mul (gcd_k_odd m n h0 hm hn k)

lemma prod_gcd_divides_delta0 (m n : ℕ → ℕ)
  (h0 : m 0 > 0 ∧ n 0 > 0 ∧ m 0 ≠ n 0)
  (hm : ∀ k : ℕ, m (k + 1) = ((2 * m k + 1) / (2 * n k + 1) : ℚ).num)
  (hn : ∀ k : ℕ, n (k + 1) = ((2 * m k + 1) / (2 * n k + 1) : ℚ).den)
  (k : ℕ) :
  prod_gcd m n k ∣ delta m n 0 := by
  have h_cop : Nat.Coprime (prod_gcd m n k) 2 := by
    obtain ⟨c, hc⟩ := prod_gcd_odd m n h0 hm hn k; rw [hc, Nat.Coprime, Nat.gcd_comm]; norm_num
  exact (h_cop.pow_right k).dvd_of_dvd_mul_right (prod_gcd_divides m n h0 hm hn k)

lemma prod_gcd_le_delta0 (m n : ℕ → ℕ)
  (h0 : m 0 > 0 ∧ n 0 > 0 ∧ m 0 ≠ n 0)
  (hm : ∀ k : ℕ, m (k + 1) = ((2 * m k + 1) / (2 * n k + 1) : ℚ).num)
  (hn : ∀ k : ℕ, n (k + 1) = ((2 * m k + 1) / (2 * n k + 1) : ℚ).den)
  (k : ℕ) :
  prod_gcd m n k ≤ delta m n 0 := by
  have h_dvd := prod_gcd_divides_delta0 m n h0 hm hn k
  have h_pos : 0 < delta m n 0 := by
    unfold delta; rw [Nat.dist_comm]; exact Nat.dist_pos_of_ne h0.2.2.symm
  exact Nat.le_of_dvd h_pos h_dvd

lemma prod_gcd_monotone (m n : ℕ → ℕ)
  (h0 : m 0 > 0 ∧ n 0 > 0 ∧ m 0 ≠ n 0)
  (hm : ∀ k : ℕ, m (k + 1) = ((2 * m k + 1) / (2 * n k + 1) : ℚ).num)
  (hn : ∀ k : ℕ, n (k + 1) = ((2 * m k + 1) / (2 * n k + 1) : ℚ).den)
  (k : ℕ) :
  prod_gcd m n k ≤ prod_gcd m n (k + 1) := by
  rw [prod_gcd]; apply Nat.le_mul_of_pos_right; unfold gcd_k; apply Nat.gcd_pos_of_pos_left; omega

lemma monotone_trans (m n : ℕ → ℕ)
  (h0 : m 0 > 0 ∧ n 0 > 0 ∧ m 0 ≠ n 0)
  (hm : ∀ k : ℕ, m (k + 1) = ((2 * m k + 1) / (2 * n k + 1) : ℚ).num)
  (hn : ∀ k : ℕ, n (k + 1) = ((2 * m k + 1) / (2 * n k + 1) : ℚ).den)
  {a b : ℕ} (hab : a ≤ b) :
  prod_gcd m n a ≤ prod_gcd m n b := by
  induction hab with
  | refl => rfl
  | step h ih => exact Nat.le_trans ih (prod_gcd_monotone m n h0 hm hn _)

lemma prod_gcd_stabilizes (m n : ℕ → ℕ)
  (h0 : m 0 > 0 ∧ n 0 > 0 ∧ m 0 ≠ n 0)
  (hm : ∀ k : ℕ, m (k + 1) = ((2 * m k + 1) / (2 * n k + 1) : ℚ).num)
  (hn : ∀ k : ℕ, n (k + 1) = ((2 * m k + 1) / (2 * n k + 1) : ℚ).den) :
  ∃ N : ℕ, ∀ k ≥ N, gcd_k m n k = 1 := by
  let S := Set.range (prod_gcd m n)
  have hs_fin : S.Finite := (Set.finite_le_nat _).subset (by rintro _ ⟨k, rfl⟩; exact prod_gcd_le_delta0 _ _ h0 hm hn k)
  obtain ⟨N, hN⟩ : ∃ N, prod_gcd m n N = hs_fin.toFinset.max' ⟨1, (Set.Finite.mem_toFinset hs_fin).2 ⟨0, rfl⟩⟩ := (Set.Finite.mem_toFinset hs_fin).1 (Finset.max'_mem _ _)
  refine ⟨N, fun k hk => ?_⟩
  have hk_eq : prod_gcd m n k = prod_gcd m n N := le_antisymm (by rw [hN]; exact Finset.le_max' _ _ ((Set.Finite.mem_toFinset hs_fin).2 ⟨k, rfl⟩)) (monotone_trans m n h0 hm hn hk)
  have hsucc : prod_gcd m n (k + 1) = prod_gcd m n N := le_antisymm (by rw [hN]; exact Finset.le_max' _ _ ((Set.Finite.mem_toFinset hs_fin).2 ⟨k + 1, rfl⟩)) (monotone_trans m n h0 hm hn (hk.trans k.le_succ))
  have h_pos : 0 < prod_gcd m n k := (monotone_trans m n h0 hm hn k.zero_le).trans_lt' Nat.zero_lt_one
  exact Nat.eq_of_mul_eq_mul_left h_pos ((hsucc.trans hk_eq.symm).trans (mul_one _).symm)

theorem putnam_2025_a1 (m n : ℕ → ℕ)
  (h0 : m 0 > 0 ∧ n 0 > 0 ∧ m 0 ≠ n 0)
  (hm : ∀ k : ℕ, m (k + 1) = ((2 * m k + 1) / (2 * n k + 1) : ℚ).num)
  (hn : ∀ k : ℕ, n (k + 1) = ((2 * m k + 1) / (2 * n k + 1) : ℚ).den):
  {k | ¬ (2 * m k + 1).Coprime (2 * n k + 1)}.Finite := by
  obtain ⟨N, hN⟩ := prod_gcd_stabilizes m n h0 hm hn
  refine (Set.finite_lt_nat N).subset fun k hk => ?_
  by_contra hcontra
  exact hk (hN k (not_lt.mp hcontra))
