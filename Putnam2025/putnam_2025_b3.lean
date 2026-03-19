import Mathlib
set_option linter.style.maxHeartbeats false in
set_option maxHeartbeats 0 in
-- Complex proof requires extended timeout
open Classical

-- Helper: 2025 = 135 * 15
lemma factor_2025 : (2025 : ℕ) = 135 * 15 := by norm_num

-- Helper: Factorization of 2025^n - 15^n
lemma factor_diff (n : ℕ) (_hn : 0 < n) :
    (2025 : ℕ) ^ n - 15 ^ n = 15 ^ n * (135 ^ n - 1) := by
  rw [factor_2025, mul_pow, mul_comm (135 ^ n), Nat.mul_sub_left_distrib, mul_one]

-- Helper: 1 is in S
lemma one_mem_S (S : Set ℕ) (hS : S.Nonempty)
    (h : ∀ n ∈ S, ∀ d : ℕ, 0 < d → d ∣ 2025 ^ n - 15 ^ n → d ∈ S) :
    1 ∈ S :=
  let ⟨m, hm⟩ := hS
  h m hm 1 (by decide) (one_dvd _)

-- Helper: If n is coprime to 15, then n is coprime to 135
lemma coprime_135_of_coprime_15
    (n : ℕ) (h : Nat.Coprime n 15) : Nat.Coprime n 135 :=
  Nat.Coprime.coprime_dvd_right (show 135 ∣ 15 ^ 3 by norm_num) (Nat.Coprime.pow_right 3 h)

-- Helper: If m is coprime to 15, then 135^φ(m) ≡ 1 (mod m)
lemma euler_135 (m : ℕ) (_hm : 0 < m) (h : Nat.Coprime m 15) :
    135 ^ Nat.totient m ≡ 1 [MOD m] :=
  Nat.ModEq.pow_totient (coprime_135_of_coprime_15 m h).symm

-- Helper: For a prime p and k > 0, k ≤ φ(p^k)
set_option linter.style.maxHeartbeats false in
set_option maxHeartbeats 400000 in
lemma k_le_totient_prime_pow
    {p k : ℕ} (hp : Nat.Prime p) (hk : 0 < k) :
    k ≤ Nat.totient (p ^ k) := by
  rw [Nat.totient_prime_pow hp (by omega)]
  suffices h : k ≤ p ^ (k - 1) by
    calc k = k * 1 := (mul_one k).symm
      _ ≤ p ^ (k - 1) * (p - 1) :=
        Nat.mul_le_mul h (Nat.le_sub_one_of_lt hp.one_lt)
  induction k with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simp
    | succ n =>
      calc n + 2 ≤ 2 * (n + 1) := by omega
        _ ≤ p * p ^ n :=
          Nat.mul_le_mul hp.two_le (ih (by omega))
        _ = p ^ (n + 1) := by ring

set_option linter.style.maxHeartbeats false in
set_option maxHeartbeats 800000 in
lemma exists_witness (m : ℕ) (hm : 1 < m) :
    ∃ n : ℕ, 0 < n ∧ n < m ∧ m ∣ (2025 ^ n - 15 ^ n) := by
  use Nat.totient m
  refine ⟨Nat.totient_pos.mpr (by omega),
         by apply Nat.totient_lt; omega, ?_⟩
  rw [factor_diff (Nat.totient m) (Nat.totient_pos.mpr (by omega))]
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hpk
  by_cases hk : k = 0
  · subst hk; simp
  · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk
    by_cases h15 : p ∣ 15
    · -- p | 15: p^k | 15^φ(m)
      apply dvd_mul_of_dvd_left
      exact dvd_trans (pow_dvd_pow_of_dvd h15 _)
        (Nat.pow_dvd_pow 15
          (le_trans (k_le_totient_prime_pow hp hk_pos)
            (Nat.le_of_dvd
              (Nat.totient_pos.mpr (by omega))
              (Nat.totient_dvd_of_dvd hpk))))
    · -- p ∤ 15: p^k | 135^φ(m) - 1
      apply dvd_mul_of_dvd_right
      have hcop : Nat.Coprime p 15 :=
        (hp.coprime_iff_not_dvd).mpr h15
      have hcop135 : Nat.Coprime 135 (p ^ k) :=
        (coprime_135_of_coprime_15 p hcop).symm.pow_right k
      have hmod :
          135 ^ m.totient ≡ 1 [MOD p ^ k] := by
        obtain ⟨c, hc⟩ := Nat.totient_dvd_of_dvd hpk
        rw [hc, pow_mul]
        exact (Nat.ModEq.pow_totient hcop135).pow c |>.trans (by rw [one_pow])
      exact (Nat.modEq_iff_dvd'
        (Nat.one_le_pow _ 135 (by norm_num))).mp
        hmod.symm

theorem putnam_2025_b3 (S : Set ℕ)
  (hS : S.Nonempty)
  (_h0 : ∀ n ∈ S, 0 < n)
  (h : ∀ n ∈ S, ∀ d : ℕ, 0 < d → d ∣ 2025 ^ n - 15 ^ n → d ∈ S)
  (n : ℕ)
  (hn : 0 < n):
  n ∈ S := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => contradiction
    | succ n' =>
      by_cases h1 : n' + 1 = 1
      · rw [h1]; exact one_mem_S S hS h
      · have hn_gt : 1 < n' + 1 := by omega
        obtain ⟨k, hk_pos, hk_lt, hk_div⟩ :=
          exists_witness (n' + 1) hn_gt
        exact h k (ih k hk_lt hk_pos) (n' + 1) (Nat.succ_pos _) hk_div
