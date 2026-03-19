import Mathlib

set_option linter.style.setOption false
set_option linter.style.longLine false
set_option maxHeartbeats 6400000

namespace Putnam2025A6

variable {b : ℕ → ℤ}

noncomputable def PS (b : ℕ → ℤ) (n : ℕ) : ℤ := ∏ i ∈ Finset.range n, (1 + 4 * b i)

private lemma bp (hb0 : b 0 = 0) (hb : ∀ n, b (n + 1) = 2 * b n ^ 2 + b n + 1) (n : ℕ) :
    b n % 2 = ↑(n % 2) := by
  induction n with
  | zero => simp [hb0]
  | succ n ih => rw [hb]; omega

private lemma bnn (hb0 : b 0 = 0) (hb : ∀ n, b (n + 1) = 2 * b n ^ 2 + b n + 1) (n : ℕ) :
    0 ≤ b n := by
  induction n with
  | zero => rw [hb0]
  | succ n ih => rw [hb]; nlinarith [sq_nonneg (b n)]

private lemma bps (hb0 : b 0 = 0) (hb : ∀ n, b (n + 1) = 2 * b n ^ 2 + b n + 1) (n : ℕ)
    (hn : 1 ≤ n) : 0 < b n := by
  induction n with
  | zero => omega
  | succ n ih => rw [hb]; nlinarith [sq_nonneg (b n), bnn hb0 hb n]

private lemma b_grow (hb0 : b 0 = 0) (hb : ∀ n, b (n + 1) = 2 * b n ^ 2 + b n + 1) (n : ℕ) :
    b n + 1 ≤ b (n + 1) := by
  rw [hb]; nlinarith [sq_nonneg (b n)]

private lemma ddv (hb0 : b 0 = 0) (hb : ∀ n, b (n + 1) = 2 * b n ^ 2 + b n + 1)
    (N a : ℕ) (ha : (2 : ℤ) ^ a ∣ b N) (i : ℕ) : (2 : ℤ) ^ a ∣ (b (N + i) - b i) := by
  induction i with
  | zero => simpa [hb0] using ha
  | succ i ih =>
    rw [show N + (i + 1) = (N + i) + 1 from by omega, hb (N + i), hb i]
    have : 2 * b (N + i) ^ 2 + b (N + i) + 1 - (2 * b i ^ 2 + b i + 1) =
           (b (N + i) - b i) * (1 + 2 * (b (N + i) + b i)) := by ring
    rw [this]; exact dvd_mul_of_dvd_left ih _

private lemma sev (hb0 : b 0 = 0) (hb : ∀ n, b (n + 1) = 2 * b n ^ 2 + b n + 1)
    (N i : ℕ) (hN : 2 ∣ N) : (2 : ℤ) ∣ (b (N + i) + b i) := by
  have h1 := bp hb0 hb (N + i)
  have h2 := bp hb0 hb i
  omega

private lemma sq_diff_dvd (hb0 : b 0 = 0) (hb : ∀ n, b (n + 1) = 2 * b n ^ 2 + b n + 1)
    (N a : ℕ) (ha : (2 : ℤ) ^ a ∣ b N) (hN : 2 ∣ N) (i : ℕ) :
    (2 : ℤ) ^ (a + 1) ∣ (b (N + i) ^ 2 - b i ^ 2) := by
  have : b (N + i) ^ 2 - b i ^ 2 = (b (N + i) - b i) * (b (N + i) + b i) := by ring
  rw [this, pow_succ]
  exact mul_dvd_mul (ddv hb0 hb N a ha i) (sev hb0 hb N i hN)

private lemma telesc (hb : ∀ n, b (n + 1) = 2 * b n ^ 2 + b n + 1) (m N : ℕ) :
    b (m + N) - b m = ↑N + 2 * Finset.sum (Finset.range N) (fun i => b (m + i) ^ 2) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show m + (N + 1) = (m + N) + 1 from by omega, hb (m + N), Finset.sum_range_succ]
    push_cast; linarith

private lemma main_cong (hb0 : b 0 = 0) (hb : ∀ n, b (n + 1) = 2 * b n ^ 2 + b n + 1)
    (N a : ℕ) (ha : (2 : ℤ) ^ a ∣ b N) (hN : 2 ∣ N) :
    (2 : ℤ) ^ (a + 2) ∣ (b (2 * N) - 2 * b N) := by
  have h1 := telesc hb N N
  rw [show N + N = 2 * N from by omega] at h1
  have h2 := telesc hb 0 N
  simp only [zero_add] at h2; rw [hb0] at h2
  have h3 : b (2 * N) - 2 * b N = 2 * Finset.sum (Finset.range N) (fun i => b (N + i) ^ 2 - b i ^ 2) := by
    rw [Finset.sum_sub_distrib]; linarith
  rw [h3, show (a + 2 : ℕ) = 1 + (a + 1) from by omega, pow_add, pow_one]
  exact mul_dvd_mul_left 2 (Finset.dvd_sum (fun i _ => sq_diff_dvd hb0 hb N a ha hN i))

private lemma ji (hb0 : b 0 = 0) (hb : ∀ n, b (n + 1) = 2 * b n ^ 2 + b n + 1)
    (k : ℕ) (hk : 1 ≤ k) : (2 : ℤ) ^ (k + 1) ∣ b (2 ^ k) ∧ ¬ (2 : ℤ) ^ (k + 2) ∣ b (2 ^ k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0; norm_num [hb 1, hb 0, hb0]
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      obtain ⟨hdvd, hndvd⟩ := ih hk1
      have hN_even : (2 : ℕ) ∣ 2 ^ k := dvd_pow_self 2 (by omega : k ≠ 0)
      have hcong := main_cong hb0 hb (2 ^ k) (k + 1) hdvd hN_even
      rw [show k + 1 + 2 = k + 3 from by omega, show 2 * 2 ^ k = 2 ^ (k + 1) from by ring] at hcong
      constructor
      · have h2b : (2 : ℤ) ^ (k + 2) ∣ 2 * b (2 ^ k) := by
          simpa [show (k + 2 : ℕ) = 1 + (k + 1) from by omega, pow_add] using mul_dvd_mul_left 2 hdvd
        have herr : (2 : ℤ) ^ (k + 2) ∣ (b (2 ^ (k + 1)) - 2 * b (2 ^ k)) :=
          dvd_trans (pow_dvd_pow 2 (by omega : k + 2 ≤ k + 3)) hcong
        have : b (2 ^ (k + 1)) = 2 * b (2 ^ k) + (b (2 ^ (k + 1)) - 2 * b (2 ^ k)) := by ring
        rw [this]; exact dvd_add h2b herr
      · intro habs
        have h2b_abs : (2 : ℤ) ^ (k + 3) ∣ 2 * b (2 ^ k) := by
          have : 2 * b (2 ^ k) = b (2 ^ (k + 1)) - (b (2 ^ (k + 1)) - 2 * b (2 ^ k)) := by ring
          rw [this]; exact dvd_sub habs hcong
        have : (2 : ℤ) ^ (k + 2) ∣ b (2 ^ k) := by
          rw [show (k + 3 : ℕ) = 1 + (k + 2) from by omega, pow_add, pow_one] at h2b_abs
          exact (mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)).mp h2b_abs
        exact hndvd this

private lemma int_dvd_natAbs (a : ℤ) (k : ℕ) (ha : 0 < a) : (2 : ℤ) ^ k ∣ a ↔ (2 : ℕ) ^ k ∣ a.natAbs := by
  rw [show (2 : ℤ) ^ k = ↑((2 : ℕ) ^ k) from by push_cast; ring, show a = ↑a.natAbs from by omega]
  exact_mod_cast Iff.rfl

private lemma pvieq (n : ℤ) (hn : 0 < n) (k : ℕ)
    (h1 : (2 : ℤ) ^ k ∣ n) (h2 : ¬ (2 : ℤ) ^ (k + 1) ∣ n) : padicValInt 2 n = k := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  simp only [padicValInt]
  have hna : n.natAbs ≠ 0 := by omega
  apply le_antisymm
  · by_contra hlt; push_neg at hlt
    exact h2 ((int_dvd_natAbs n (k + 1) hn).mpr ((padicValNat_dvd_iff_le hna).mpr (by omega)))
  · exact (padicValNat_dvd_iff_le hna).mp ((int_dvd_natAbs n k hn).mp h1)

private lemma TP_cong (hb0 : b 0 = 0) (hb : ∀ n, b (n + 1) = 2 * b n ^ 2 + b n + 1)
    (N a : ℕ) (ha : (2 : ℤ) ^ a ∣ b N) (n : ℕ) :
    (2 : ℤ) ^ (a + 2) ∣ ((∏ i ∈ Finset.range n, (1 + 4 * b (N + i))) - PS b n) := by
  induction n with
  | zero => simp [PS]
  | succ n ih =>
    rw [Finset.prod_range_succ, PS, Finset.prod_range_succ]
    have key : (∏ i ∈ Finset.range n, (1 + 4 * b (N + i))) * (1 + 4 * b (N + n)) -
               (∏ i ∈ Finset.range n, (1 + 4 * b i)) * (1 + 4 * b n) =
               ((∏ i ∈ Finset.range n, (1 + 4 * b (N + i))) - (∏ i ∈ Finset.range n, (1 + 4 * b i))) * (1 + 4 * b (N + n)) +
               (∏ i ∈ Finset.range n, (1 + 4 * b i)) * (4 * (b (N + n) - b n)) := by ring
    rw [key]; apply dvd_add
    · exact dvd_mul_of_dvd_left ih _
    · have hd := ddv hb0 hb N a ha n
      have : (2 : ℤ) ^ (a + 2) ∣ 4 * (b (N + n) - b n) := by
        rw [show (4 : ℤ) = 2 ^ 2 from by norm_num, show (a + 2 : ℕ) = 2 + a from by omega, pow_add]
        exact mul_dvd_mul_left _ hd
      exact dvd_mul_of_dvd_right this _

private lemma sq_minus_one_val (P : ℤ) (k : ℕ) (hk : 1 ≤ k)
    (hdvd : (2 : ℤ) ^ (k + 1) ∣ (P - 1)) (hndvd : ¬ (2 : ℤ) ^ (k + 2) ∣ (P - 1)) :
    (2 : ℤ) ^ (k + 2) ∣ (P ^ 2 - 1) ∧ ¬ (2 : ℤ) ^ (k + 3) ∣ (P ^ 2 - 1) := by
  have hfact : P ^ 2 - 1 = (P - 1) * (P + 1) := by ring
  rw [hfact]
  have h4_dvd_Pm1 : (4 : ℤ) ∣ (P - 1) := dvd_trans (by simpa using pow_dvd_pow 2 (by omega : 2 ≤ k + 1)) hdvd
  have h2_dvd_Pp1 : (2 : ℤ) ∣ (P + 1) := by omega
  have hn4_dvd_Pp1 : ¬ (4 : ℤ) ∣ (P + 1) := by
    intro h4p; have : (4 : ℤ) ∣ (P + 1 - (P - 1)) := dvd_sub h4p h4_dvd_Pm1; simp at this
  constructor
  · exact (by simpa [pow_succ] using mul_dvd_mul hdvd h2_dvd_Pp1)
  · intro habs
    obtain ⟨a, ha⟩ := hdvd; obtain ⟨c, hc⟩ := h2_dvd_Pp1
    rw [ha, hc, show 2 ^ (k + 1) * a * (2 * c) = 2 ^ (k + 2) * (a * c) from by ring] at habs
    have h2ac : (2 : ℤ) ∣ a * c :=
      (mul_dvd_mul_iff_left (show (2 : ℤ) ^ (k + 2) ≠ 0 by positivity)).mp (by simpa [pow_succ] using habs)
    have ha_odd : ¬ (2 : ℤ) ∣ a := fun h2a =>
      hndvd <| ha.symm ▸ (by simpa [pow_succ] using mul_dvd_mul_left (2 ^ (k + 1)) h2a)
    have hc_odd : ¬ (2 : ℤ) ∣ c := fun h2c =>
      hn4_dvd_Pp1 <| hc.symm ▸ (by simpa using mul_dvd_mul_left 2 h2c)
    have h2_prime : Prime (2 : ℤ) := Int.prime_iff_natAbs_prime.mpr Nat.prime_two
    exact ha_odd ((h2_prime.dvd_mul.mp h2ac).elim id (fun h => absurd h hc_odd))

private lemma prod_val (hb0 : b 0 = 0) (hb : ∀ n, b (n + 1) = 2 * b n ^ 2 + b n + 1)
    (k : ℕ) (hk : 1 ≤ k)
    (hji : ∀ j, 1 ≤ j → j ≤ k → (2 : ℤ) ^ (j + 1) ∣ b (2 ^ j)) :
    (2 : ℤ) ^ (k + 1) ∣ (PS b (2 ^ k) - 1) ∧ ¬ (2 : ℤ) ^ (k + 2) ∣ (PS b (2 ^ k) - 1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0; simp only [Nat.zero_add, pow_one]
      have hb1 : b 1 = 1 := by rw [hb, hb0]; norm_num
      have hPS2 : PS b 2 = 5 := by simp [PS, Finset.prod_range_succ, hb0, hb1]
      constructor <;> rw [hPS2] <;> omega
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      have hji_k : ∀ j, 1 ≤ j → j ≤ k → (2 : ℤ) ^ (j + 1) ∣ b (2 ^ j) :=
        fun j hj1 hjk => hji j hj1 (le_trans hjk (Nat.le_succ k))
      obtain ⟨hdvd_ps, hndvd_ps⟩ := ih hk1 hji_k
      have hdvd_bk : (2 : ℤ) ^ (k + 1) ∣ b (2 ^ k) := hji k hk1 (Nat.le_succ k)
      set P := PS b (2 ^ k)
      set T := ∏ i ∈ Finset.range (2 ^ k), (1 + 4 * b (2 ^ k + i))
      have hsplit : PS b (2 ^ (k + 1)) = P * T := by
        simp only [PS, P, T]; rw [show 2 ^ (k + 1) = 2 ^ k + 2 ^ k from by ring, Finset.prod_range_add]
      have hcong := TP_cong hb0 hb (2 ^ k) (k + 1) hdvd_bk (2 ^ k)
      rw [show k + 1 + 2 = k + 3 from by omega] at hcong
      have halg : P * T - 1 = (P ^ 2 - 1) + P * (T - P) := by ring
      obtain ⟨h_sq_dvd, h_sq_ndvd⟩ := sq_minus_one_val P k hk1 hdvd_ps hndvd_ps
      have hP_odd : ¬ (2 : ℤ) ∣ P := by
        intro h2P; have : (2 : ℤ) ∣ (P - 1) := dvd_trans (pow_dvd_pow 2 (by omega : 1 ≤ k + 1)) hdvd_ps; omega
      have h_cross : (2 : ℤ) ^ (k + 3) ∣ P * (T - P) := dvd_mul_of_dvd_right hcong P
      rw [hsplit, halg]
      constructor
      · have : k + 1 + 1 = k + 2 := by omega
        rw [this]; exact dvd_add h_sq_dvd (dvd_trans (pow_dvd_pow 2 (by omega : k + 2 ≤ k + 3)) h_cross)
      · intro habs
        apply h_sq_ndvd
        have h := dvd_sub habs h_cross
        rwa [show P ^ 2 - 1 + P * (T - P) - P * (T - P) = P ^ 2 - 1 from by ring] at h

private lemma linearize (hb0 : b 0 = 0) (hb : ∀ n, b (n + 1) = 2 * b n ^ 2 + b n + 1)
    (k : ℕ) (hdvd : (2 : ℤ) ^ (k + 1) ∣ b (2 ^ k)) (n : ℕ) :
    (2 : ℤ) ^ (2 * k + 3) ∣ (b (n + 2 ^ k) - b n - b (2 ^ k) * PS b n) := by
  induction n with
  | zero => simp [hb0, show PS b 0 = 1 from by simp [PS], show 0 + 2 ^ k = 2 ^ k from by omega]
  | succ n ih =>
    set N := 2 ^ k; set D := b (n + N) - b n
    have hD : (2 : ℤ) ^ (k + 1) ∣ D := by
      have := ddv hb0 hb N (k + 1) hdvd n
      rwa [show N + n = n + N from by omega] at this
    have hD2 : (2 : ℤ) ^ (2 * k + 3) ∣ 2 * D ^ 2 := by
      rw [show 2 * k + 3 = 1 + 2 * (k + 1) from by omega, pow_add, pow_one, sq,
          show 2 * (k + 1) = (k + 1) + (k + 1) from by omega, pow_add]
      exact mul_dvd_mul (dvd_refl 2) (mul_dvd_mul hD hD)
    have hrec : b (n + 1 + N) - b (n + 1) - b N * PS b (n + 1) =
        (D - b N * PS b n) * (1 + 4 * b n) + 2 * D ^ 2 := by
      simp only [show PS b (n + 1) = PS b n * (1 + 4 * b n) from by
        simp [PS, Finset.prod_range_succ]]
      rw [show n + 1 + N = (n + N) + 1 from by omega, hb (n + N), hb n]
      simp only [D, N]; ring
    rw [hrec]; exact dvd_add (dvd_mul_of_dvd_left ih _) hD2

private lemma diff_pos (hb0 : b 0 = 0) (hb : ∀ n, b (n + 1) = 2 * b n ^ 2 + b n + 1)
    (N : ℕ) (hN : 1 ≤ N) : 0 < b (2 * N) - 2 * b N := by
  have h1 := telesc hb N N
  rw [show N + N = 2 * N from by omega] at h1
  have h2 := telesc hb 0 N
  simp only [zero_add] at h2; rw [hb0] at h2
  have h3 : b (2 * N) - 2 * b N = 2 * Finset.sum (Finset.range N) (fun i => b (N + i) ^ 2 - b i ^ 2) := by
    rw [Finset.sum_sub_distrib]; linarith
  rw [h3]
  have hsum_pos : 0 < Finset.sum (Finset.range N) (fun i => b (N + i) ^ 2 - b i ^ 2) := by
    apply Finset.sum_pos
    · intro i _
      have hbi_nn := bnn hb0 hb i
      have hbNi_nn := bnn hb0 hb (N + i)
      have hgrow : b i < b (N + i) := by
        have hmono : ∀ m, b m < b (m + 1) := fun m => by linarith [b_grow hb0 hb m]
        have hmono_d : ∀ (d : ℕ), 1 ≤ d → b i < b (i + d) := by
          intro d hd; induction d with
          | zero => omega
          | succ d ihd =>
            by_cases hd0 : d = 0
            · subst hd0; simp; exact hmono i
            · have hid := ihd (by omega); have hstep := hmono (i + d); rw [show i + (d + 1) = i + d + 1 from by omega]; linarith
        rw [show N + i = i + N from by omega]; exact hmono_d N hN
      nlinarith
    · exact ⟨0, Finset.mem_range.mpr (by omega)⟩
  linarith

theorem putnam_2025_a6
    (b : ℕ → ℤ)
    (hb0 : b 0 = 0)
    (hb : ∀ n, b (n + 1) = 2 * b n ^ 2 + b n + 1) :
    ∀ k ≥ 1, padicValInt 2 (b (2 ^ (k + 1)) - 2 * b (2 ^ k)) = 2 * k + 2 := by
  intro k hk
  have hji_all := ji hb0 hb
  obtain ⟨hdvd_bk, hndvd_bk⟩ := hji_all k hk
  have hji_le : ∀ j, 1 ≤ j → j ≤ k → (2 : ℤ) ^ (j + 1) ∣ b (2 ^ j) :=
    fun j hj1 hjk => (hji_all j hj1).1
  obtain ⟨hdvd_ps, hndvd_ps⟩ := prod_val hb0 hb k hk hji_le
  -- linearize at n = 2^k gives:
  -- 2^(2k+3) | (b(2^k + 2^k) - b(2^k) - b(2^k) * PS(2^k))
  -- i.e. 2^(2k+3) | (b(2^(k+1)) - b(2^k) - b(2^k) * PS(2^k))
  have hlin := linearize hb0 hb k hdvd_bk (2 ^ k)
  rw [show 2 ^ k + 2 ^ k = 2 ^ (k + 1) from by ring] at hlin
  -- So b(2^(k+1)) - 2*b(2^k) = b(2^k) * (PS(2^k) - 1) + E where 2^(2k+3) | E
  -- where E = b(2^(k+1)) - b(2^k) - b(2^k)*PS(2^k)
  set A := b (2 ^ k)
  set B := PS b (2 ^ k) - 1
  set E := b (2 ^ (k + 1)) - A - A * PS b (2 ^ k)
  have hdecomp : b (2 ^ (k + 1)) - 2 * A = A * B + E := by simp only [A, B, E]; ring
  have hE : (2 : ℤ) ^ (2 * k + 3) ∣ E := hlin
  -- Now A = b(2^k) has 2^(k+1) ∥ A, and B = PS(2^k)-1 has 2^(k+1) ∥ B
  -- So 2^(2k+2) ∥ A*B (since A*B has exact 2-adic val (k+1)+(k+1) = 2k+2)
  -- And 2^(2k+3) | E, so 2^(2k+2) ∥ (A*B + E)
  -- Use the assembly pattern
  obtain ⟨a, ha⟩ := hdvd_bk
  obtain ⟨c, hc⟩ := hdvd_ps
  have ha_odd : ¬ (2 : ℤ) ∣ a := fun h2a =>
    hndvd_bk <| ha.symm ▸ (by simpa [pow_succ] using mul_dvd_mul_left (2 ^ (k + 1)) h2a)
  have hc_odd : ¬ (2 : ℤ) ∣ c := fun h2c =>
    hndvd_ps <| hc.symm ▸ (by simpa [pow_succ] using mul_dvd_mul_left (2 ^ (k + 1)) h2c)
  have hab : A * B = 2 ^ (2 * k + 2) * (a * c) := by
    rw [ha, hc, show 2 ^ (k + 1) * a * (2 ^ (k + 1) * c) = 2 ^ (k + 1) * 2 ^ (k + 1) * (a * c) from by ring]
    congr 1; rw [show (2 : ℤ) ^ (k + 1) * 2 ^ (k + 1) = 2 ^ (2 * k + 2) from by ring]
  have hab_odd : ¬ (2 : ℤ) ∣ (a * c) := by
    intro hab_even
    have h2_prime : Prime (2 : ℤ) := Int.prime_iff_natAbs_prime.mpr Nat.prime_two
    exact ha_odd ((h2_prime.dvd_mul.mp hab_even).elim id (fun h => absurd h hc_odd))
  have hdvd_sum : (2 : ℤ) ^ (2 * k + 2) ∣ (b (2 ^ (k + 1)) - 2 * A) := by
    rw [hdecomp]; apply dvd_add
    · rw [hab]; exact dvd_mul_right _ _
    · exact dvd_trans (pow_dvd_pow 2 (by omega : 2 * k + 2 ≤ 2 * k + 3)) hE
  have hndvd_sum : ¬ (2 : ℤ) ^ (2 * k + 3) ∣ (b (2 ^ (k + 1)) - 2 * A) := by
    intro habs
    apply hab_odd
    have h1 : (2 : ℤ) ^ (2 * k + 3) ∣ A * B := by
      rw [hdecomp] at habs
      have : A * B = (A * B + E) - E := by ring
      rw [this]; exact dvd_sub habs hE
    rw [hab, show (2 * k + 3 : ℕ) = (2 * k + 2) + 1 from by omega, pow_succ] at h1
    exact (mul_dvd_mul_iff_left (show (2 : ℤ) ^ (2 * k + 2) ≠ 0 by positivity)).mp h1
  have hpos : 0 < b (2 ^ (k + 1)) - 2 * b (2 ^ k) := by
    have := diff_pos hb0 hb (2 ^ k) (Nat.one_le_two_pow)
    rwa [show 2 * 2 ^ k = 2 ^ (k + 1) from by ring] at this
  exact pvieq (b (2 ^ (k + 1)) - 2 * A) hpos (2 * k + 2) hdvd_sum hndvd_sum

end Putnam2025A6