import Mathlib
set_option maxHeartbeats 400000
open BigOperators Real Nat Topology Rat

noncomputable section

section Part1

lemma rpow_quarter_of_pow_four (n : PNat) :
    ((n : Real) ^ 4) ^ ((1 : Real) / 4) = (n : Real) := by
  rw [← rpow_natCast (↑↑n : Real) 4]
  have h : (0 : Real) ≤ (↑↑n : Real) := by positivity
  rw [← rpow_mul h]
  norm_num

lemma existence_quarter :
    ∃ g : PNat → PNat, ∀ n : PNat,
      (g (n + 1) : Real) - (g n : Real) ≥ (g (g n) : Real) ^ ((1 : Real) / 4) := by
  use (fun n => n ^ 2)
  intro n
  dsimp only
  rw [show (n ^ 2) ^ 2 = n ^ 4 from by ring]
  push_cast
  rw [rpow_quarter_of_pow_four]
  nlinarith [n.one_le, PNat.one_le n]

end Part1

section Part2

def expSeq (r : Real) : Nat → Real
  | 0 => 1
  | k + 1 => r * (expSeq r k) ^ 2 + 1

lemma quadratic_pos_of_r_gt_quarter (r : Real) (hr : r > 1 / 4) (x : Real) :
    r * x ^ 2 - x + 1 > 0 := by
  nlinarith [sq_nonneg (2 * r * x - 1)]

lemma expSeq_strictMono (r : Real) (hr : r > 1 / 4) :
    StrictMono (expSeq r) := by
  apply strictMono_of_lt_succ
  intro n _
  change expSeq r n < expSeq r (n + 1)
  simp only [expSeq]
  linarith [quadratic_pos_of_r_gt_quarter r hr (expSeq r n)]

set_option maxHeartbeats 800000 in
lemma expSeq_tendsto_atTop (r : Real) (hr : r > 1 / 4) :
    Filter.Tendsto (expSeq r) Filter.atTop Filter.atTop := by
  have h_mono : Monotone (expSeq r) := (expSeq_strictMono r hr).monotone
  refine Filter.tendsto_atTop_atTop_of_monotone h_mono ?_
  by_contra h_bdd
  push_neg at h_bdd
  obtain ⟨b, hb⟩ := h_bdd
  have h_bddAbove : BddAbove (Set.range (expSeq r)) :=
    ⟨b, by rintro _ ⟨n, rfl⟩; exact (hb n).le⟩
  obtain ⟨L, hL⟩ := Real.tendsto_of_bddAbove_monotone h_bddAbove h_mono
  have hL_shift : Filter.Tendsto (fun n => expSeq r (n + 1)) Filter.atTop (nhds L) :=
    hL.comp (Filter.tendsto_add_atTop_nat 1)
  have h_alg : Filter.Tendsto (fun n => expSeq r (n + 1)) Filter.atTop (nhds (r * L ^ 2 + 1)) :=
    (tendsto_const_nhds.mul (hL.pow 2)).add tendsto_const_nhds
  have hL_eq : L = r * L ^ 2 + 1 := tendsto_nhds_unique hL_shift h_alg
  linarith [quadratic_pos_of_r_gt_quarter r hr L]

lemma g_strictMono {r : Real} {g : PNat → PNat} (hr : r > 0)
    (hg : ∀ n : PNat, (g (n + 1) : Real) - (g n : Real) ≥
      (g (g n) : Real) ^ r) :
    StrictMono g := by
  apply strictMono_of_lt_succ
  intro n _
  specialize hg n
  have h1 : 1 ≤ (g (g n) : Real) := by exact_mod_cast PNat.one_le _
  have h2 : 1 ≤ (g (g n) : Real) ^ r := Real.one_le_rpow h1 hr.le
  have h3 : 1 ≤ (g (n + 1) : Real) - (g n : Real) := le_trans h2 hg
  rw [le_sub_iff_add_le] at h3
  change g n < g (n + 1)
  exact_mod_cast (show (g n : Real) + 1 ≤ (g (n + 1) : Real) by linarith)

lemma g_ge_id {r : Real} {g : PNat → PNat} (hr : r > 0)
    (hg : ∀ n : PNat, (g (n + 1) : Real) - (g n : Real) ≥
      (g (g n) : Real) ^ r) :
    ∀ n : PNat, (n : Real) ≤ (g n : Real) := by
  intro n
  have h := (g_strictMono hr hg).id_le n
  exact_mod_cast h

lemma expSeq_ge_one (r : Real) (hr : r > 1 / 4) (k : Nat) :
    expSeq r k ≥ 1 := by
  induction k with
  | zero => simp only [expSeq, le_refl]
  | succ k ih =>
    simp only [expSeq]
    nlinarith [sq_nonneg (expSeq r k)]

lemma expSeq_pos (r : Real) (hr : r > 1 / 4) (k : Nat) :
    expSeq r k > 0 := by
  linarith [expSeq_ge_one r hr k]

def GrowthBound (r : Real) (g : PNat → PNat) (k : Nat) : Prop :=
  ∃ c : Real, c > 0 ∧ ∃ N : Nat,
    ∀ n : PNat, (n : Nat) ≥ N →
      (g n : Real) ≥ c * (n : Real) ^ (expSeq r k)

lemma growthBound_base {r : Real} {g : PNat → PNat} (hr : r > 0)
    (hg : ∀ n : PNat, (g (n + 1) : Real) - (g n : Real) ≥
      (g (g n) : Real) ^ r) :
    GrowthBound r g 0 := by
  refine ⟨1, one_pos, 1, fun n _ => ?_⟩
  simp only [expSeq, rpow_one, one_mul]
  exact g_ge_id hr hg n

lemma sum_Ico_sub (f : ℕ → ℝ) {m n : ℕ} (h : m ≤ n) :
    ∑ i ∈ Finset.Ico m n, (f (i + 1) - f i) = f n - f m := by
  induction n with
  | zero => simp [Nat.le_zero.mp h]
  | succ n ih =>
    by_cases hmn : m ≤ n
    · rw [Finset.sum_Ico_succ_top hmn, ih hmn]; ring
    · have hm : m = n + 1 := by omega
      subst hm; simp

set_option maxHeartbeats 12800000 in
lemma growthBound_step {r : Real} {g : PNat → PNat}
    (hr : r > 1 / 4) (hr0 : r > 0)
    (hg : ∀ n : PNat, (g (n + 1) : Real) - (g n : Real) ≥
      (g (g n) : Real) ^ r)
    (hge : ∀ n : PNat, (n : Real) ≤ (g n : Real))
    (k : Nat) (hk : GrowthBound r g k) :
    GrowthBound r g (k + 1) := by
  rcases hk with ⟨c, hc, N, hN⟩
  set a := expSeq r k with ha_def
  set α := r * a ^ 2 with hα_def
  set ce := c ^ (r * (1 + a)) with hce_def
  have ha_pos : a > 0 := expSeq_pos r hr k
  have hce_pos : ce > 0 := rpow_pos_of_pos hc _
  have hα_nn : α ≥ 0 := by positivity
  have hc_nn : (0 : ℝ) ≤ c := le_of_lt hc
  have h_step : ∀ (i : ℕ+), (i : ℕ) ≥ N →
      (g (i + 1) : ℝ) - (g i : ℝ) ≥ ce * (i : ℝ) ^ α := by
    intro i hi
    have hi_nn : (0 : ℝ) ≤ (i : ℝ) := by exact_mod_cast i.pos.le
    calc (g (i + 1) : ℝ) - (g i : ℝ) ≥ (g (g i) : ℝ) ^ r := hg i
      _ ≥ (c * (c * (i : ℝ) ^ a) ^ a) ^ r := by
        apply rpow_le_rpow (by positivity)
        · calc (g (g i) : ℝ) ≥ c * (g i : ℝ) ^ a :=
              hN (g i) (by exact_mod_cast le_trans (by exact_mod_cast hi : (N : ℝ) ≤ ↑↑i) (hge i))
            _ ≥ c * (c * (i : ℝ) ^ a) ^ a := by gcongr; exact hN i hi
        · exact le_of_lt hr0
      _ = ce * (i : ℝ) ^ α := by
        rw [hce_def, hα_def, show a ^ 2 = a * a from sq a]
        rw [mul_rpow hc_nn (rpow_nonneg hi_nn a), ← rpow_mul hi_nn a a]
        rw [mul_rpow hc_nn (mul_nonneg (rpow_nonneg hc_nn a) (rpow_nonneg hi_nn (a * a)))]
        rw [mul_rpow (rpow_nonneg hc_nn a) (rpow_nonneg hi_nn (a * a))]
        rw [← rpow_mul hc_nn a r, ← rpow_mul hi_nn (a * a) r, ← mul_assoc, ← rpow_add hc]
        congr 1 <;> ring_nf
  refine ⟨ce / 2 * (1 / 4) ^ α, by positivity, max (2 * N + 2) 4, fun n hn => ?_⟩
  set M := (n : ℕ) / 2 with hM_def
  have hM_ge_N : M ≥ N := by omega
  have hM_pos : 0 < M := by omega
  have hM_le_n : M ≤ (n : ℕ) := Nat.div_le_self _ _
  let f : ℕ → ℝ := fun i => if h : 0 < i then (g ⟨i, h⟩ : ℝ) else 0
  have hf_diff : ∀ i ∈ Finset.Ico M (n : ℕ),
      f (i + 1) - f i ≥ ce * (M : ℝ) ^ α := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    have hi_pos : 0 < i := by omega
    simp only [f, dif_pos (show 0 < i + 1 by omega), dif_pos hi_pos]
    have heq : (⟨i, hi_pos⟩ : ℕ+) + 1 = ⟨i + 1, by omega⟩ := by ext; simp
    rw [← heq]
    calc (g (⟨i, hi_pos⟩ + 1) : ℝ) - (g ⟨i, hi_pos⟩ : ℝ)
        ≥ ce * ((⟨i, hi_pos⟩ : ℕ+) : ℝ) ^ α := h_step ⟨i, hi_pos⟩ (by simp; omega)
      _ ≥ ce * (M : ℝ) ^ α := by
        apply mul_le_mul_of_nonneg_left _ (le_of_lt hce_pos)
        apply rpow_le_rpow (by positivity : (0 : ℝ) ≤ M) _ hα_nn
        push_cast; exact_mod_cast hi.1
  have hsum_ge : ∑ i ∈ Finset.Ico M (n : ℕ), (f (i + 1) - f i) ≥
      (((n : ℕ) - M : ℕ) : ℝ) * (ce * (M : ℝ) ^ α) := by
    calc ∑ i ∈ Finset.Ico M (n : ℕ), (f (i + 1) - f i)
        ≥ ∑ _ ∈ Finset.Ico M (n : ℕ), (ce * (M : ℝ) ^ α) := Finset.sum_le_sum hf_diff
      _ = _ := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  have hgn_ge : (g n : ℝ) ≥ ∑ i ∈ Finset.Ico M (n : ℕ), (f (i + 1) - f i) := by
    rw [sum_Ico_sub f hM_le_n]
    simp only [f, dif_pos n.pos, dif_pos hM_pos]
    have : (⟨(n : ℕ), n.pos⟩ : ℕ+) = n := by ext; rfl
    rw [this]
    linarith [show (g ⟨M, hM_pos⟩ : ℝ) ≥ 0 from by exact_mod_cast (g ⟨M, hM_pos⟩).pos.le]
  have hgn_bound : (g n : ℝ) ≥ (((n : ℕ) - M : ℕ) : ℝ) * (ce * (M : ℝ) ^ α) :=
    le_trans hsum_ge hgn_ge
  have hn_sub_M : (((n : ℕ) - M : ℕ) : ℝ) ≥ (n : ℝ) / 2 := by
    have h1 : ((n : ℕ) - M) * 2 ≥ (n : ℕ) := by omega
    have h2 : (((n : ℕ) - M : ℕ) : ℝ) * 2 ≥ (n : ℝ) := by exact_mod_cast h1
    linarith
  have hM_ge : (M : ℝ) ≥ (n : ℝ) / 4 := by
    have h1 : M * 4 ≥ (n : ℕ) := by omega
    have h2 : (M : ℝ) * 4 ≥ (n : ℝ) := by exact_mod_cast h1
    linarith
  have hexp_eq : expSeq r (k + 1) = α + 1 := by simp only [expSeq, hα_def]; ring
  rw [hexp_eq]
  calc (g n : ℝ) ≥ (((n : ℕ) - M : ℕ) : ℝ) * (ce * (M : ℝ) ^ α) := hgn_bound
    _ ≥ ((n : ℝ) / 2) * (ce * ((n : ℝ) / 4) ^ α) := by gcongr
    _ = ce / 2 * (1 / 4) ^ α * (n : ℝ) ^ (α + 1) := by
      rw [rpow_add (by exact_mod_cast n.pos : (0:ℝ) < ↑↑n), rpow_one]
      rw [show (↑↑n : ℝ) / 4 = (↑↑n : ℝ) * (1 / 4) from by ring]
      rw [mul_rpow (by exact_mod_cast n.pos.le : (0:ℝ) ≤ ↑↑n) (by positivity)]
      ring

lemma growthBound_all {r : Real} {g : PNat → PNat}
    (hr : r > 1 / 4)
    (hg : ∀ n : PNat, (g (n + 1) : Real) - (g n : Real) ≥
      (g (g n) : Real) ^ r) :
    ∀ k, GrowthBound r g k := by
  have hr0 : r > 0 := by linarith
  have hge := g_ge_id hr0 hg
  intro k
  induction k with
  | zero => exact growthBound_base hr0 hg
  | succ k ih =>
    exact growthBound_step hr hr0 hg hge k ih

set_option maxHeartbeats 12800000 in
lemma growthBound_contradiction {r : Real} {g : PNat → PNat}
    (hr : r > 1 / 4)
    (hg : ∀ n : PNat, (g (n + 1) : Real) - (g n : Real) ≥
      (g (g n) : Real) ^ r)
    (hall : ∀ k, GrowthBound r g k) : False := by
  have hr0 : r > 0 := by linarith
  have hmono : StrictMono g := g_strictMono hr0 hg
  have hge : ∀ n : ℕ+, n ≤ g n := fun n => hmono.id_le n
  obtain ⟨K, hK⟩ : ∃ K, expSeq r K > 2 / r := by
    obtain ⟨K, hK⟩ := (Filter.tendsto_atTop.mp
      (expSeq_tendsto_atTop r hr) (2 / r + 1)).exists
    exact ⟨K, by linarith⟩
  set a := expSeq r K
  have hra : r * a > 2 := by
    have := mul_lt_mul_of_pos_right hK hr0
    simp [ne_of_gt hr0] at this; linarith
  obtain ⟨c, hc, N0, hgr⟩ := hall K
  have hcr : c ^ r > 0 := rpow_pos_of_pos hc r
  have hra2 : r * a - 2 > 0 := by linarith
  obtain ⟨N1, hN1cr, hN1N0, hN1_3⟩ : ∃ N1 : ℕ,
      c ^ r * (N1 : ℝ) ^ (r * a - 2) ≥ 1 ∧ N1 ≥ N0 ∧ N1 ≥ 3 := by
    have ht : Filter.Tendsto (fun n : ℕ => c ^ r * (n : ℝ) ^ (r * a - 2))
        Filter.atTop Filter.atTop :=
      (Filter.Tendsto.const_mul_atTop hcr (tendsto_rpow_atTop hra2)).comp
        tendsto_natCast_atTop_atTop
    have hev := Filter.tendsto_atTop.mp ht 1
    rw [Filter.eventually_atTop] at hev
    obtain ⟨M, hM⟩ := hev
    exact ⟨max (max N0 3) M, hM _ (le_max_right _ _),
      le_trans (le_max_left _ _) (le_max_left _ _),
      le_trans (le_max_right _ _) (le_max_left _ _)⟩
  have hsq : ∀ n : ℕ+, (n : ℕ) ≥ N1 →
      (g (n + 1) : ℝ) ≥ (g n : ℝ) ^ (2 : ℕ) := by
    intro n hn
    have hgp : (0 : ℝ) < (g n : ℝ) := by positivity
    have h1 := hgr (g n) (le_trans (le_trans hN1N0 hn) (hge n))
    have h3 : (g (g n) : ℝ) ^ r ≥ c ^ r * (g n : ℝ) ^ (r * a) :=
      calc (g (g n) : ℝ) ^ r ≥ (c * (g n : ℝ) ^ a) ^ r :=
            rpow_le_rpow (by positivity) h1 hr0.le
        _ = c ^ r * (g n : ℝ) ^ (r * a) := by
            rw [mul_rpow hc.le (rpow_nonneg hgp.le _)]; congr 1
            rw [show ((g n : ℝ) ^ a) ^ r = (g n : ℝ) ^ (a * r) from
              (rpow_mul hgp.le a r).symm]; ring_nf
    have h4 : c ^ r * (g n : ℝ) ^ (r * a) ≥ (g n : ℝ) ^ (2 : ℕ) := by
      have hk : c ^ r * (g n : ℝ) ^ (r * a) =
          (c ^ r * (g n : ℝ) ^ (r * a - 2)) * (g n : ℝ) ^ (2 : ℕ) := by
        rw [mul_assoc]; congr 1
        rw [show (g n : ℝ) ^ (2 : ℕ) = (g n : ℝ) ^ (2 : ℝ) from
          (rpow_natCast (g n : ℝ) 2).symm]
        rw [show (g n : ℝ) ^ (r * a - 2) * (g n : ℝ) ^ (2 : ℝ) =
          (g n : ℝ) ^ (r * a - 2 + 2) from
          (rpow_add (by positivity) (r * a - 2) 2).symm]
        congr 1; ring
      have h5 : c ^ r * (g n : ℝ) ^ (r * a - 2) ≥ 1 :=
        calc c ^ r * (g n : ℝ) ^ (r * a - 2)
            ≥ c ^ r * (N1 : ℝ) ^ (r * a - 2) := by
              gcongr; exact_mod_cast le_trans hn (hge n)
          _ ≥ 1 := hN1cr
      rw [hk]; nlinarith [sq_nonneg (g n : ℝ)]
    linarith [hg n]
  let N1p : ℕ+ := ⟨N1, by omega⟩
  let n0 : ℕ+ := N1p + 1
  have hn0_val : (n0 : ℕ) = N1 + 1 := rfl
  have hgsq : (g n0 : ℝ) ≥ (N1 : ℝ) ^ (2 : ℕ) :=
    calc (g n0 : ℝ) ≥ (g N1p : ℝ) ^ (2 : ℕ) :=
          hsq N1p (show (N1p : ℕ) ≥ N1 from le_refl _)
      _ ≥ (N1 : ℝ) ^ (2 : ℕ) := by gcongr; exact_mod_cast hge N1p
  have hgn0_large : (g n0 : ℕ) ≥ (n0 : ℕ) + 3 := by
    have : (g n0 : ℝ) ≥ (n0 : ℝ) + 3 := by
      rw [hn0_val]; push_cast
      nlinarith [show (N1 : ℝ) ≥ 3 from by exact_mod_cast hN1_3]
    exact_mod_cast (show (n0 : ℝ) + 3 ≤ (g n0 : ℝ) by linarith)
  let S := (g n0 : ℕ) - (n0 : ℕ)
  have hS3 : S ≥ 3 := by change (g n0 : ℕ) - (n0 : ℕ) ≥ 3; omega
  let mk (j : ℕ) : ℕ+ := ⟨(n0 : ℕ) + 1 + j, by omega⟩
  have hmks (j : ℕ) : mk (j + 1) = mk j + 1 :=
    PNat.eq (by change (n0 : ℕ) + 1 + (j + 1) = ((n0 : ℕ) + 1 + j) + 1; omega)
  have hmk0 : mk 0 = n0 + 1 :=
    PNat.eq (by change (n0 : ℕ) + 1 + 0 = (n0 : ℕ) + 1; omega)
  have hmkg (j : ℕ) : (mk j : ℕ) ≥ N1 := by
    change (n0 : ℕ) + 1 + j ≥ N1; rw [hn0_val]; omega
  have hiter : ∀ j, (g (mk j) : ℝ) ≥ (g (n0 + 1) : ℝ) ^ (2 ^ j) := by
    intro j; induction j with
    | zero => simp [hmk0]
    | succ j ih =>
      calc (g (mk (j + 1)) : ℝ) = (g (mk j + 1) : ℝ) := by rw [hmks]
        _ ≥ (g (mk j) : ℝ) ^ (2 : ℕ) := hsq (mk j) (hmkg j)
        _ ≥ ((g (n0 + 1) : ℝ) ^ (2 ^ j)) ^ (2 : ℕ) := by gcongr
        _ = (g (n0 + 1) : ℝ) ^ (2 ^ j * 2) := by rw [pow_mul]
        _ = (g (n0 + 1) : ℝ) ^ (2 ^ (j + 1)) := by rw [pow_succ]
  have hmkS : mk (S - 1) = g n0 :=
    PNat.eq (by change (n0 : ℕ) + 1 + (S - 1) = (g n0 : ℕ); rw [hn0_val]; omega)
  have hgg : (g (g n0) : ℝ) ≥ (g (n0 + 1) : ℝ) ^ (2 ^ (S - 1)) := by
    have := hiter (S - 1); rw [hmkS] at this; exact this
  have hgn1p : (g (n0 + 1) : ℝ) > 0 := by positivity
  have hchain : (g (n0 + 1) : ℝ) ≥
      (g (n0 + 1) : ℝ) ^ (r * ((2 : ℝ) ^ (S - 1))) := by
    calc (g (n0 + 1) : ℝ) ≥ (g (g n0) : ℝ) ^ r := by linarith [hg n0]
      _ ≥ ((g (n0 + 1) : ℝ) ^ (2 ^ (S - 1))) ^ r :=
          rpow_le_rpow (by positivity) hgg hr0.le
      _ = (g (n0 + 1) : ℝ) ^ (((2 ^ (S - 1) : ℕ) : ℝ) * r) := by
          rw [(rpow_natCast _ _).symm, rpow_mul hgn1p.le]
      _ = (g (n0 + 1) : ℝ) ^ (r * ((2 : ℝ) ^ (S - 1))) := by
          push_cast; ring_nf
  have hexp : r * (2 : ℝ) ^ (S - 1) > 1 := by
    have h4 : (2 : ℝ) ^ (S - 1 : ℕ) ≥ (2 : ℝ) ^ 2 := by
      gcongr
      · norm_num
      · omega
    have h4_2 : (2 : ℝ) ^ 2 = 4 := by norm_num
    rw [h4_2] at h4
    nlinarith
  have hbase : (g (n0 + 1) : ℝ) > 1 := by
    have h1 : (g (n0 + 1) : ℕ) ≥ 2 := by
      have h2 : (n0 + 1 : ℕ+) ≤ g (n0 + 1) := hge (n0 + 1)
      have h3 : ((n0 + 1 : ℕ+) : ℕ) ≥ 2 := by change N1 + 1 + 1 ≥ 2; omega
      exact le_trans h3 h2
    exact_mod_cast show (1 : ℕ) < (g (n0 + 1) : ℕ) by omega
  have := rpow_lt_rpow_of_exponent_lt hbase hexp
  rw [rpow_one] at this; linarith

lemma impossibility_gt_quarter (r : Real) (hr : r > 1 / 4) :
    ¬∃ g : PNat → PNat, ∀ n : PNat,
      (g (n + 1) : Real) - (g n : Real) ≥ (g (g n) : Real) ^ r := by
  intro ⟨g, hg⟩
  exact growthBound_contradiction hr hg (growthBound_all hr hg)

end Part2

section Part2Alt

lemma set_downward_closed :
    ∀ r r' : Real, r' ≤ r →
      r ∈ {r : Real | ∃ g : PNat → PNat, ∀ n : PNat,
        (g (n + 1) : Real) - (g n : Real) ≥ (g (g n) : Real) ^ r} →
      r' ∈ {r : Real | ∃ g : PNat → PNat, ∀ n : PNat,
        (g (n + 1) : Real) - (g n : Real) ≥ (g (g n) : Real) ^ r} := by
  intro r r' hr' ⟨g, hg⟩
  refine ⟨g, fun n => ?_⟩
  have h1 : (↑↑(g (g n)) : Real) ^ r' ≤ (↑↑(g (g n)) : Real) ^ r :=
    Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast (g (g n)).one_le) hr'
  linarith [hg n]

end Part2Alt

theorem putnam_2025_b6 :
  IsGreatest {r : Real | ∃ g : PNat → PNat, ∀ n : PNat,
    (g (n + 1) : Real) - (g n : Real) ≥ (g (g n) : Real) ^ r}
    (1 / 4 : Real) := by
  constructor
  · exact existence_quarter
  · intro r hr
    by_contra h_gt
    push_neg at h_gt
    exact impossibility_gt_quarter r h_gt hr

end