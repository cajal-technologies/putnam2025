import Mathlib
set_option pp.numericTypes true
set_option pp.funBinderTypes true
set_option maxHeartbeats 0
open BigOperators Real Nat Topology Rat MeasureTheory Set Real

private lemma mono_diff_nonneg {f : ℝ → ℝ}
    (hfm : StrictMono f) (x y : ℝ) :
    0 ≤ (y - x) * (f y - f x) := by
  obtain h | h := le_total x y
  · exact mul_nonneg (by linarith) (by linarith [hfm.monotone h])
  · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith [hfm.monotone h])

private lemma mono_diff_pos {f : ℝ → ℝ}
    (hfm : StrictMono f) {x y : ℝ} (hne : x ≠ y) :
    0 < (y - x) * (f y - f x) := by
  rcases lt_or_gt_of_ne hne with hxy | hxy
  · exact mul_pos (by linarith) (by linarith [hfm hxy])
  · exact mul_pos_of_neg_of_neg (by linarith) (by linarith [hfm hxy])

-- Helper: angle existence for polar coordinates
private lemma exists_angle' (b c : ℝ) (h : 0 < b ^ 2 + c ^ 2) :
    ∃ θ : ℝ, b = Real.sqrt (b ^ 2 + c ^ 2) * Real.cos θ ∧
              c = Real.sqrt (b ^ 2 + c ^ 2) * Real.sin θ := by
  set z : ℂ := ⟨b, c⟩
  have hz : z ≠ 0 := by
    intro heq; simp [Complex.ext_iff] at heq; nlinarith [heq.1, heq.2]
  have hnorm : ‖z‖ = Real.sqrt (b ^ 2 + c ^ 2) := by
    simp only [Complex.norm_def, z]; congr 1; simp [Complex.normSq_apply, sq]
  use z.arg
  have h1 := Complex.cos_arg hz; have h2 := Complex.sin_arg z
  rw [hnorm] at h1 h2
  exact ⟨by field_simp at h1; linarith, by field_simp at h2; linarith⟩

-- Helper: volume of Euclidean disk in ℝ × ℝ
private noncomputable def eucDisk' (r : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ^ 2 + p.2 ^ 2 ≤ r ^ 2}

private lemma measurableSet_eucDisk' (r : ℝ) : MeasurableSet (eucDisk' r) :=
  measurableSet_le ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2))
    measurable_const

set_option linter.style.longLine false in
set_option linter.unusedSimpArgs false in
private lemma volume_eucDisk' (r : ℝ) (hr : 0 ≤ r) :
    volume (eucDisk' r) = ENNReal.ofReal (π * r ^ 2) := by
  have hcomp := (volume_preserving_finTwoArrow ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
  rw [← hcomp.measure_preimage (measurableSet_eucDisk' r).nullMeasurableSet]
  convert_to volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r) = _
  · congr 1; ext x
    simp only [mem_preimage, Function.comp, eucDisk', mem_setOf_eq,
      Metric.mem_closedBall, EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp [MeasurableEquiv.finTwoArrow, MeasurableEquiv.toLp, WithLp.ofLp,
      Real.dist_eq, sq_abs, Real.sqrt_le_left hr]
  · rw [EuclideanSpace.volume_closedBall, Fintype.card_fin,
      Real.sq_sqrt (le_of_lt Real.pi_pos)]
    have : (↑(2 : ℕ) : ℝ) / 2 + 1 = (2 : ℝ) := by norm_num
    rw [this, Real.Gamma_two, div_one, ← ENNReal.ofReal_pow hr,
      ← ENNReal.ofReal_mul (pow_nonneg hr 2)]
    congr 1; ring

private lemma R_meas' {f : ℝ → ℝ} (hfm : Measurable f) :
    MeasurableSet { x : ℝ × ℝ | 0 ≤ x.1 ∧ x.1 ≤ 1 ∧ 0 ≤ x.2 ∧ x.2 ≤ f x.1 } := by
  measurability

private lemma fiber_eq_ite {f : ℝ → ℝ} (hf : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x) (x : ℝ) :
    Prod.mk x ⁻¹' { p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ f p.1 } =
    if x ∈ Icc (0:ℝ) 1 then Icc 0 (f x) else ∅ := by
  ext y; simp only [mem_preimage, mem_setOf_eq, mem_Icc]
  split_ifs with hx
  · exact ⟨fun ⟨_, _, h3, h4⟩ => ⟨h3, h4⟩, fun ⟨h3, h4⟩ => ⟨hx.1, hx.2, h3, h4⟩⟩
  · simp only [mem_empty_iff_false, iff_false]; rintro ⟨h1, h2, _, _⟩; exact hx ⟨h1, h2⟩

private lemma inner_integral_x1 {f : ℝ → ℝ} (hf : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x) (x : ℝ) :
    ∫ y : ℝ, ({ p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ f p.1 }).indicator
      (fun p : ℝ × ℝ => p.1) (x, y) ∂volume =
    if x ∈ Icc (0:ℝ) 1 then x * f x else 0 := by
  have h_fiber := fiber_eq_ite hf x
  have h_eq : (fun y : ℝ => ({ p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ f p.1 }).indicator
      (fun p : ℝ × ℝ => p.1) (x, y)) =
    (fun y : ℝ => (Prod.mk x ⁻¹' { p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ f p.1 }).indicator (fun _ => x) y) := by
    ext y; simp [indicator, mem_preimage]
  rw [h_eq, integral_indicator (by rw [h_fiber]; split_ifs <;> [exact measurableSet_Icc; exact MeasurableSet.empty]),
      integral_const]
  simp only [Measure.real, Measure.restrict_apply_univ]
  rw [h_fiber]
  split_ifs with hx
  · rw [Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal (hf x hx), smul_eq_mul, mul_comm]
  · simp [measure_empty]

private lemma icc_to_interval' {g : ℝ → ℝ} :
    ∫ x in Icc (0:ℝ) 1, g x ∂volume = ∫ x in (0:ℝ)..1, g x := by
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  congr 1; exact Measure.restrict_congr_set Ioc_ae_eq_Icc.symm

private lemma ite_lintegral_to_set' {g : ℝ → ENNReal} :
    ∫⁻ x : ℝ, (if x ∈ Icc (0:ℝ) 1 then g x else 0) ∂volume = ∫⁻ x in Icc (0:ℝ) 1, g x ∂volume := by
  convert lintegral_indicator measurableSet_Icc g using 1
  congr 1; ext x; simp [indicator]

-- R' = {v | 0 ≤ v.1 ∧ v.1 ≤ 1 ∧ v.2 ∈ eucDisk'(f v.1)}
set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
private lemma R'_equiv' {f : ℝ → ℝ} (hf : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x) :
    { v : ℝ × ℝ × ℝ |
      ∃ x ∈ { p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ f p.1 },
      ∃ θ : ℝ, v.1 = x.1 ∧ v.2.1 = x.2 * cos θ ∧ v.2.2 = x.2 * sin θ } =
    { v : ℝ × ℝ × ℝ | 0 ≤ v.1 ∧ v.1 ≤ 1 ∧ v.2.1 ^ 2 + v.2.2 ^ 2 ≤ (f v.1) ^ 2 } := by
  ext ⟨a, b, c⟩
  simp only [mem_setOf_eq]
  constructor
  · rintro ⟨⟨x₁, x₂⟩, ⟨h1, h2, h3, h4⟩, θ, rfl, rfl, rfl⟩
    exact ⟨h1, h2, by nlinarith [sin_sq_add_cos_sq θ, mul_self_le_mul_self h3 h4]⟩
  · intro ⟨ha1, ha2, hbc⟩
    by_cases h0 : b ^ 2 + c ^ 2 = 0
    · have hb : b = 0 := by nlinarith [sq_nonneg b, sq_nonneg c]
      have hc : c = 0 := by nlinarith [sq_nonneg b, sq_nonneg c]
      exact ⟨(a, 0), ⟨ha1, ha2, le_refl 0, hf a ⟨ha1, ha2⟩⟩, 0, rfl, by simp [hb], by simp [hc]⟩
    · have hpos : 0 < b ^ 2 + c ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h0)
      obtain ⟨θ, hθb, hθc⟩ := exists_angle' b c hpos
      refine ⟨(a, Real.sqrt (b ^ 2 + c ^ 2)),
        ⟨ha1, ha2, Real.sqrt_nonneg _,
         le_of_le_of_eq (Real.sqrt_le_sqrt hbc) (Real.sqrt_sq (hf a ⟨ha1, ha2⟩))⟩,
        θ, rfl, ?_, ?_⟩ <;> simp only [Prod.snd] <;> [exact hθb; exact hθc]

private lemma R'_alt_meas {f : ℝ → ℝ} (hfm : Measurable f) :
    MeasurableSet { v : ℝ × ℝ × ℝ | 0 ≤ v.1 ∧ v.1 ≤ 1 ∧ v.2.1 ^ 2 + v.2.2 ^ 2 ≤ (f v.1) ^ 2 } := by
  measurability

private lemma R'_fiber_eq {f : ℝ → ℝ} (hf : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x) (a : ℝ) :
    Prod.mk a ⁻¹' { v : ℝ × ℝ × ℝ | 0 ≤ v.1 ∧ v.1 ≤ 1 ∧ v.2.1 ^ 2 + v.2.2 ^ 2 ≤ (f v.1) ^ 2 } =
    if a ∈ Icc (0:ℝ) 1 then eucDisk' (f a) else ∅ := by
  ext ⟨b, c⟩; simp only [mem_preimage, mem_setOf_eq, eucDisk', mem_Icc]
  split_ifs with ha
  · exact ⟨fun ⟨_, _, h3⟩ => h3, fun h3 => ⟨ha.1, ha.2, h3⟩⟩
  · simp only [mem_empty_iff_false, iff_false]; exact fun ⟨h1, h2, _⟩ => ha ⟨h1, h2⟩

set_option linter.unusedSimpArgs false in
private lemma inner_integral_x2 {f : ℝ → ℝ} (hf : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x) (a : ℝ) :
    ∫ bc : ℝ × ℝ, ({ v : ℝ × ℝ × ℝ | 0 ≤ v.1 ∧ v.1 ≤ 1 ∧ v.2.1 ^ 2 + v.2.2 ^ 2 ≤ (f v.1) ^ 2 }).indicator
      (fun v : ℝ × ℝ × ℝ => v.1) (a, bc) ∂volume =
    if a ∈ Icc (0:ℝ) 1 then a * (π * (f a) ^ 2) else 0 := by
  have h_fiber := R'_fiber_eq hf a
  have h_eq : (fun bc : ℝ × ℝ =>
      ({ v : ℝ × ℝ × ℝ | 0 ≤ v.1 ∧ v.1 ≤ 1 ∧ v.2.1 ^ 2 + v.2.2 ^ 2 ≤ (f v.1) ^ 2 }).indicator
      (fun v : ℝ × ℝ × ℝ => v.1) (a, bc)) =
    (fun bc : ℝ × ℝ => (Prod.mk a ⁻¹' { v : ℝ × ℝ × ℝ | 0 ≤ v.1 ∧ v.1 ≤ 1 ∧ v.2.1 ^ 2 + v.2.2 ^ 2 ≤ (f v.1) ^ 2 }).indicator
      (fun _ => a) bc) := by
    ext bc; simp [indicator, mem_preimage]
  rw [h_eq, integral_indicator (by rw [h_fiber]; split_ifs <;> [exact measurableSet_eucDisk' _; exact MeasurableSet.empty]),
      integral_const]
  simp only [Measure.real, Measure.restrict_apply_univ]
  rw [h_fiber]
  split_ifs with ha
  · rw [volume_eucDisk' (f a) (hf a ha), ENNReal.toReal_ofReal (by positivity : 0 ≤ π * (f a) ^ 2),
        smul_eq_mul]; ring
  · simp [measure_empty]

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
  x₁ < x₂ := by
  intro R x₁ R' x₂
  set A := ∫ x in (0 : ℝ)..1, f x with hA_def
  set B := ∫ x in (0 : ℝ)..1, x * f x with hB_def
  set C := ∫ x in (0 : ℝ)..1, (f x) ^ 2 with hC_def
  set E := ∫ x in (0 : ℝ)..1, x * (f x) ^ 2 with hE_def
  have hf_pos : ∀ x ∈ Ioc (0 : ℝ) 1, 0 < f x := by
    intro x ⟨hx0, _⟩; exact lt_of_le_of_lt (hf 0 ⟨le_refl _, zero_le_one⟩) (hfm hx0)
  have hf1_pos : 0 < f 1 := hf_pos 1 ⟨by norm_num, le_refl _⟩
  have hA_pos : 0 < A := by
    apply intervalIntegral.integral_pos (by norm_num : (0 : ℝ) < 1)
    · exact hfc.continuousOn
    · intro x hx; exact le_of_lt (hf_pos x hx)
    · exact ⟨1, right_mem_Icc.mpr (by norm_num), hf1_pos⟩
  have hC_pos : 0 < C := by
    apply intervalIntegral.integral_pos (by norm_num : (0 : ℝ) < 1)
    · exact (hfc.pow 2).continuousOn
    · intro x _; exact sq_nonneg _
    · exact ⟨1, right_mem_Icc.mpr (by norm_num), pow_pos hf1_pos 2⟩
  have hx1_eq : x₁ = B / A := by
    have hR_meas : MeasurableSet R := R_meas' hfc.measurable
    have hvol_eq : (volume R).toReal = A := by
      rw [Measure.volume_eq_prod, Measure.prod_apply hR_meas]
      show (∫⁻ (x : ℝ), volume (Prod.mk x ⁻¹' { p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ f p.1 }) ∂volume).toReal = A
      simp_rw [fiber_eq_ite hf, apply_ite volume, Real.volume_Icc, sub_zero, measure_empty]
      rw [ite_lintegral_to_set']
      rw [← integral_eq_lintegral_of_nonneg_ae (f := f)
        (by filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx; exact hf x hx)
        (hfc.aestronglyMeasurable.restrict)]
      exact icc_to_interval'
    have hint_eq : ∫ p in R, p.1 ∂volume = B := by
      rw [← integral_indicator hR_meas, Measure.volume_eq_prod]
      have hR_sub : R ⊆ Icc (0:ℝ) 1 ×ˢ Icc 0 (f 1) := by
        intro ⟨x, y⟩ hxy; simp only [R, mem_setOf_eq] at hxy
        exact ⟨⟨hxy.1, hxy.2.1⟩, ⟨hxy.2.2.1, le_trans hxy.2.2.2 (hfm.monotone hxy.2.1)⟩⟩
      have h_int_on : IntegrableOn (fun p : ℝ × ℝ => p.1) R volume :=
        (ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) continuous_fst.continuousOn).mono_set hR_sub
      have h_integrable : Integrable (R.indicator (fun p : ℝ × ℝ => p.1)) (volume.prod volume) := by
        rw [← Measure.volume_eq_prod]; exact h_int_on.integrable_indicator hR_meas
      rw [integral_prod _ h_integrable]
      show ∫ x : ℝ, (∫ y : ℝ, ({ p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ f p.1 }).indicator
        (fun p : ℝ × ℝ => p.1) (x, y) ∂volume) ∂volume = B
      simp_rw [inner_integral_x1 hf]
      have : (fun x => if x ∈ Icc (0:ℝ) 1 then x * f x else 0) = (Icc (0:ℝ) 1).indicator (fun x => x * f x) := by
        ext x; simp [indicator]
      rw [this, integral_indicator measurableSet_Icc, icc_to_interval']
    show (⨍ p in R, p.1) = B / A
    rw [setAverage_eq, Measure.real, hvol_eq, hint_eq, smul_eq_mul, inv_mul_eq_div]
  have hx2_eq : x₂ = E / C := by
    have hR'_eq : R' = { v : ℝ × ℝ × ℝ | 0 ≤ v.1 ∧ v.1 ≤ 1 ∧ v.2.1 ^ 2 + v.2.2 ^ 2 ≤ (f v.1) ^ 2 } :=
      R'_equiv' hf
    have hS_meas : MeasurableSet { v : ℝ × ℝ × ℝ | 0 ≤ v.1 ∧ v.1 ≤ 1 ∧ v.2.1 ^ 2 + v.2.2 ^ 2 ≤ (f v.1) ^ 2 } :=
      R'_alt_meas hfc.measurable
    have hS_sub : { v : ℝ × ℝ × ℝ | 0 ≤ v.1 ∧ v.1 ≤ 1 ∧ v.2.1 ^ 2 + v.2.2 ^ 2 ≤ (f v.1) ^ 2 } ⊆
        Icc (0:ℝ) 1 ×ˢ Metric.closedBall (0 : ℝ × ℝ) (f 1) := by
      intro ⟨a, b, c⟩ hv; simp only [mem_setOf_eq] at hv
      refine ⟨⟨hv.1, hv.2.1⟩, Metric.mem_closedBall.mpr ?_⟩
      rw [Prod.dist_eq]; simp only [Prod.fst_zero, Prod.snd_zero, Real.dist_eq, sub_zero]
      have hfa_le : f a ≤ f 1 := hfm.monotone hv.2.1
      have hfa_nn : 0 ≤ f a := hf a ⟨hv.1, hv.2.1⟩
      have hfa_sq : b ^ 2 + c ^ 2 ≤ (f 1) ^ 2 := by
        have : 0 ≤ (f 1 - f a) * (f 1 + f a) := mul_nonneg (by linarith) (by linarith)
        nlinarith [hv.2.2]
      apply max_le
      · rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (le_of_lt hf1_pos)]
        exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg c])
      · rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (le_of_lt hf1_pos)]
        exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg b])
    have hvol_eq : (volume R').toReal = π * C := by
      rw [hR'_eq, Measure.volume_eq_prod, Measure.prod_apply hS_meas]
      simp_rw [R'_fiber_eq hf, apply_ite volume, measure_empty]
      have hvol_rw : (fun a : ℝ => if a ∈ Icc (0:ℝ) 1 then volume (eucDisk' (f a)) else 0) =
          (fun a : ℝ => if a ∈ Icc (0:ℝ) 1 then ENNReal.ofReal (π * (f a) ^ 2) else 0) := by
        ext a; split_ifs with ha
        · exact volume_eucDisk' (f a) (hf a ha)
        · rfl
      rw [hvol_rw, ite_lintegral_to_set',
          ← integral_eq_lintegral_of_nonneg_ae (f := fun a => π * (f a) ^ 2)
            (by filter_upwards [ae_restrict_mem measurableSet_Icc] with a ha
                exact mul_nonneg (le_of_lt Real.pi_pos) (sq_nonneg _))
            ((continuous_const.mul (hfc.pow 2)).aestronglyMeasurable.restrict),
          icc_to_interval',
          intervalIntegral.integral_of_le (show (0:ℝ) ≤ 1 by norm_num),
          integral_const_mul,
          ← intervalIntegral.integral_of_le (show (0:ℝ) ≤ 1 by norm_num)]
    have hint_eq : ∫ v in R', v.1 ∂volume = π * E := by
      rw [hR'_eq, ← integral_indicator hS_meas, Measure.volume_eq_prod]
      have h_int_on : IntegrableOn (fun v : ℝ × ℝ × ℝ => v.1)
          { v : ℝ × ℝ × ℝ | 0 ≤ v.1 ∧ v.1 ≤ 1 ∧ v.2.1 ^ 2 + v.2.2 ^ 2 ≤ (f v.1) ^ 2 } volume :=
        (ContinuousOn.integrableOn_compact
          (isCompact_Icc.prod (isCompact_closedBall (0 : ℝ × ℝ) (f 1))) continuous_fst.continuousOn).mono_set hS_sub
      have h_integrable : Integrable
          (({ v : ℝ × ℝ × ℝ | 0 ≤ v.1 ∧ v.1 ≤ 1 ∧ v.2.1 ^ 2 + v.2.2 ^ 2 ≤ (f v.1) ^ 2 }).indicator
            (fun v : ℝ × ℝ × ℝ => v.1))
          (volume.prod volume) := by
        rw [← Measure.volume_eq_prod]; exact h_int_on.integrable_indicator hS_meas
      rw [integral_prod _ h_integrable]
      simp_rw [inner_integral_x2 hf]
      have : (fun a => if a ∈ Icc (0:ℝ) 1 then a * (π * (f a) ^ 2) else 0) =
          (Icc (0:ℝ) 1).indicator (fun a => a * (π * (f a) ^ 2)) := by ext a; simp [indicator]
      rw [this, integral_indicator measurableSet_Icc, icc_to_interval',
          show (fun a => a * (π * (f a) ^ 2)) = (fun a => π * (a * (f a) ^ 2)) from by ext; ring,
          intervalIntegral.integral_of_le (show (0:ℝ) ≤ 1 by norm_num),
          integral_const_mul,
          ← intervalIntegral.integral_of_le (show (0:ℝ) ≤ 1 by norm_num)]
    show (⨍ v in R', v.1) = E / C
    rw [setAverage_eq, Measure.real, hvol_eq, hint_eq, smul_eq_mul, inv_mul_eq_div,
        mul_div_mul_left _ _ (ne_of_gt Real.pi_pos)]
  have hineq : A * E > B * C := by
    suffices h : 0 < A * E - B * C by linarith
    set k := B / A with hk_def
    have hif : IntervalIntegrable f volume 0 1 := hfc.continuousOn.intervalIntegrable
    have hixf : IntervalIntegrable (fun x => x * f x) volume 0 1 :=
      (continuous_id.mul hfc).continuousOn.intervalIntegrable
    have hif2 : IntervalIntegrable (fun x => (f x) ^ 2) volume 0 1 :=
      (hfc.pow 2).continuousOn.intervalIntegrable
    have hixf2 : IntervalIntegrable (fun x => x * (f x) ^ 2) volume 0 1 :=
      (continuous_id.mul (hfc.pow 2)).continuousOn.intervalIntegrable
    have hB_pos : 0 < B := intervalIntegral.integral_pos (by norm_num)
      (continuous_id.mul hfc).continuousOn (fun x hx => mul_nonneg hx.1.le (hf_pos x hx).le)
      ⟨1, right_mem_Icc.mpr (by norm_num), mul_pos one_pos hf1_pos⟩
    have hk_pos : 0 < k := div_pos hB_pos hA_pos
    have hB_lt_A : B < A := by
      have h_sub_pos : 0 < ∫ x in (0 : ℝ)..1, ((1 - x) * f x) := intervalIntegral.integral_pos (by norm_num)
        ((continuous_const.sub continuous_id).mul hfc).continuousOn (fun x hx => mul_nonneg (by linarith [hx.2]) (hf_pos x hx).le)
        ⟨1/2, ⟨by norm_num, by norm_num⟩, mul_pos (by norm_num) (hf_pos (1/2) ⟨by norm_num, by norm_num⟩)⟩
      have h_eq : ∫ x in (0 : ℝ)..1, ((1 - x) * f x) = A - B := by
        rw [show (fun x => (1 - x) * f x) = (fun x => f x - x * f x) by ext; ring, intervalIntegral.integral_sub hif hixf]
      linarith
    have hk_lt_one : k < 1 := by rwa [hk_def, div_lt_one hA_pos]
    have hk_mem : k ∈ Icc (0 : ℝ) 1 := ⟨le_of_lt hk_pos, le_of_lt hk_lt_one⟩
    set g := fun x => (x - k) * (f x - f k) * f x with hg_def
    have hg_cont : Continuous g :=
      ((continuous_id.sub continuous_const).mul (hfc.sub continuous_const)).mul hfc
    have hg_nonneg : ∀ x ∈ Ioc (0 : ℝ) 1, 0 ≤ g x := fun x hx =>
      mul_nonneg (by have := mono_diff_nonneg hfm k x; linarith) (hf_pos x hx).le
    have hg_pos_at_1 : 0 < g 1 := by
      simp only [hg_def]
      apply mul_pos (mul_pos (by linarith) _) hf1_pos
      exact sub_pos.mpr (hfm (by linarith : k < 1))
    have hint_g_pos : 0 < ∫ x in (0 : ℝ)..1, g x :=
      intervalIntegral.integral_pos (by norm_num) hg_cont.continuousOn hg_nonneg
        ⟨1, right_mem_Icc.mpr (by norm_num), hg_pos_at_1⟩
    have hkA_eq_B : k * A = B := by rw [hk_def]; field_simp
    have hint_val : ∫ x in (0 : ℝ)..1, g x = E - k * C := by
      have hg_eq : g = (fun x =>
          (x * (f x)^2 - k * (f x)^2) + (k * f k * f x - f k * (x * f x))) := by
        ext x; simp only [hg_def]; ring
      rw [hg_eq]
      rw [intervalIntegral.integral_add (hixf2.sub (hif2.const_mul k))
        ((hif.const_mul (k * f k)).sub (hixf.const_mul (f k)))]
      rw [intervalIntegral.integral_sub hixf2 (hif2.const_mul k)]
      rw [intervalIntegral.integral_sub (hif.const_mul (k * f k)) (hixf.const_mul (f k))]
      simp only [intervalIntegral.integral_const_mul]
      have : k * f k * A - f k * B = 0 := by linear_combination f k * hkA_eq_B
      linarith
    calc A * E - B * C = A * E - (k * A) * C := by rw [hkA_eq_B]
      _ = A * (E - k * C) := by ring
      _ = A * ∫ x in (0 : ℝ)..1, g x := by rw [hint_val]
      _ > 0 := mul_pos hA_pos hint_g_pos
  rw [hx1_eq, hx2_eq]; rw [div_lt_div_iff₀ hA_pos hC_pos]; linarith
