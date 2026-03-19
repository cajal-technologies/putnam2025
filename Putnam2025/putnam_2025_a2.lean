import Mathlib
set_option pp.numericTypes true
set_option pp.funBinderTypes true
set_option maxHeartbeats 0
open Classical Set Real Filter Topology

/-!
# Putnam 2025 A2: Optimal parabolic bounds for sine
-/

-- Prove the tighter Taylor bound that we need
private lemma sin_gt_sub_cube_sixth {x : ℝ} (hx : 0 < x) : x - x ^ 3 / 6 < sin x := by
  let f := fun t => sin t - (t - t^3/6)
  have h_cont : ContinuousOn f (Set.Icc 0 x) := by fun_prop
  have h_diff : DifferentiableOn ℝ f (Set.Ioo 0 x) := by fun_prop
  obtain ⟨c, ⟨hc_pos, hc_lt_x⟩, h_mvt⟩ := exists_deriv_eq_slope f hx h_cont h_diff
  have h_f0 : f 0 = 0 := by simp [f]
  suffices h : 0 < f x by
    simp [f] at h
    linarith
  have h_fx : f x = deriv f c * x := by
    have : deriv f c = f x / x := by
      rw [h_f0] at h_mvt
      simp at h_mvt
      exact h_mvt
    field_simp at this
    linarith
  rw [h_fx]
  apply mul_pos _ hx
  change deriv (fun t => sin t - (t - t^3/6)) c > 0
  norm_num
  have : 3 * c^2 / 6 = c^2 / 2 := by ring
  rw [this]
  exact one_sub_sq_div_two_lt_cos (ne_of_gt hc_pos)

private lemma sin_gt_parab_on_interval (x : ℝ) (h1 : 1 < x) (h2 : x ≤ π / 2) :
    (1 / π) * x * (π - x) < sin x := by
  have h_parabola : (1 / π) * x * (π - x) ≤ π / 4 := by
    have key : 4 * x * (π - x) ≤ π ^ 2 := by
      have : 0 ≤ (2 * x - π) ^ 2 := sq_nonneg _
      nlinarith [sq_nonneg π]
    calc (1 / π) * x * (π - x) = x * (π - x) / π := by ring
      _ = (π / 4) * (4 * x * (π - x) / π^2) := by field_simp
      _ ≤ (π / 4) * 1 := by gcongr; field_simp; exact key
      _ = π / 4 := by ring
  have h_mono : sin 1 ≤ sin x := by
    cases eq_or_lt_of_le (le_of_lt h1) with
    | inl heq => simp [heq]
    | inr hlt =>
      exact le_of_lt (sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_gt_three]) h2 hlt)
  have h_gap : π / 4 < sin 1 := by
    have five_sixths_lt_sin_one : 5 / 6 < sin 1 := by
      have h : 1 - 1^3 / 6 < sin 1 := sin_gt_sub_cube_sixth (by norm_num)
      norm_num at h
      exact h
    have pi_div_four_lt_five_sixths : π / 4 < 5 / 6 := by
      have h : π < 10 / 3 := by
        calc π < 3.15 := pi_lt_d2
          _ < 10 / 3 := by norm_num
      linarith
    calc π / 4 < 5 / 6 := pi_div_four_lt_five_sixths
      _ < sin 1 := five_sixths_lt_sin_one
  calc (1 / π) * x * (π - x) ≤ π / 4 := h_parabola
    _ < sin 1 := h_gap
    _ ≤ sin x := h_mono

lemma sin_ge_parabola_scaled (x : ℝ) (hx : x ∈ Icc 0 π) :
    (1 / π) * x * (π - x) ≤ sin x := by
  wlog h_le : x ≤ π / 2 generalizing x
  · have h_pi_sub : π - x ∈ Icc 0 π := by constructor <;> linarith [hx.1, hx.2]
    specialize this (π - x) h_pi_sub (by linarith)
    rw [sin_pi_sub] at this
    convert this using 1; ring
  rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
  · norm_num
  by_cases h1 : x ≤ 1
  · have taylor := sin_gt_sub_cube hx_pos h1
    apply le_of_lt; apply lt_of_le_of_lt _ taylor
    have lhs_eq : (1 / π) * x * (π - x) = x - x^2 / π := by field_simp
    rw [lhs_eq]
    suffices x^3 / 4 ≤ x^2 / π by linarith
    field_simp [pi_pos.ne']; ring_nf
    exact le_of_lt (calc x * π ≤ 1 * π := by gcongr
                               _ = π := by ring
                               _ < 4 := pi_lt_four)
  · exact le_of_lt (sin_gt_parab_on_interval x (by linarith) h_le)

private lemma cos_le_parabola_centered (y : ℝ) (hy : y ∈ Icc 0 (π / 2)) :
    cos y ≤ 1 - (4 / π ^ 2) * y ^ 2 := by
  rcases eq_or_lt_of_le hy.1 with rfl | hy_pos
  · simp
  · have h_cos : cos y = 1 - 2 * sin (y / 2) ^ 2 := by
      have : cos y = cos (2 * (y / 2)) := by ring_nf
      rw [this, cos_two_mul, sin_sq, cos_sq]; ring
    rw [h_cos]; apply sub_le_sub_left
    let t := y / 2
    have ht_pos : 0 < t := by unfold t; positivity
    have ht_le : t ≤ π / 4 := by unfold t; linarith [hy.2]
    have key : (2 * sqrt 2 / π) * t ≤ sin t := by
      have h_conc := strictConcaveOn_sin_Icc.concaveOn
      have h_t_mem : t ∈ Icc 0 π := ⟨by linarith, by linarith [ht_le, pi_pos]⟩
      have h_0_mem : (0:ℝ) ∈ Icc 0 π := ⟨by linarith, by linarith [pi_pos]⟩
      have h_pi4_mem : π / 4 ∈ Icc 0 π := ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
      let s := 4 * t / π
      have hs_nonneg : 0 ≤ s := by positivity
      have hs_le_one : s ≤ 1 := by unfold s; rw [div_le_one pi_pos]; linarith [ht_le]
      have h_comb : t = (1 - s) * 0 + s * (π / 4) := by unfold s; field_simp; ring
      have h_secant := h_conc.2 h_0_mem h_pi4_mem (by linarith : 0 ≤ 1 - s) hs_nonneg
        (by linarith : 1 - s + s = 1)
      simp only [sin_zero, sin_pi_div_four, zero_add, smul_eq_mul, mul_zero] at h_secant
      have rhs_eq : s * (π / 4) = t := by unfold s; field_simp
      rw [rhs_eq] at h_secant
      calc (2 * sqrt 2 / π) * t = s * (sqrt 2 / 2) := by unfold s; field_simp; ring
        _ ≤ sin t := h_secant
    have key_sq : ((2 * sqrt 2 / π) * t) ^ 2 ≤ (sin t) ^ 2 := by
      have h_nonneg : 0 ≤ (2 * sqrt 2 / π) * t := by positivity
      have h_sin_nonneg : 0 ≤ sin t := by
        apply sin_nonneg_of_nonneg_of_le_pi <;> linarith [ht_le]
      exact sq_le_sq' (by linarith [key, h_sin_nonneg, h_nonneg]) key
    have sq_simp : ((2 * sqrt 2 / π) * t) ^ 2 = (8 / π^2) * t^2 := by
      field_simp; norm_num [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    rw [sq_simp] at key_sq
    have t_eq : t = y / 2 := rfl
    rw [t_eq] at key_sq
    calc (4 / π^2) * y^2 = 2 * ((8 / π^2) * (y/2)^2) := by field_simp; ring
      _ ≤ 2 * (sin (y/2))^2 := by gcongr

lemma sin_le_parabola_scaled (x : ℝ) (hx : x ∈ Icc 0 π) :
    sin x ≤ (4 / π ^ 2) * x * (π - x) := by
  wlog h_le : x ≤ π / 2 generalizing x
  · have h_pi_sub : π - x ∈ Icc 0 π := by constructor <;> linarith [hx.1, hx.2]
    specialize this (π - x) h_pi_sub (by linarith)
    rw [sin_pi_sub] at this
    convert this using 1; ring
  let y := π / 2 - x
  have hy : y ∈ Icc 0 (π / 2) := ⟨by simp [y]; nlinarith [hx.1, h_le], by simp [y]; linarith [hx.1]⟩
  have h_sin : sin x = cos y := by
    calc sin x = sin (π/2 - y) := by simp [y]
      _ = cos y := by rw [sin_pi_div_two_sub]
  rw [h_sin]
  have h_parab : (4 / π ^ 2) * x * (π - x) = 1 - (4 / π ^ 2) * y ^ 2 := by
    field_simp [y]; ring
  rw [h_parab]
  exact cos_le_parabola_centered y hy

private lemma tendsto_sin_div_x_nhdsWithin_Ioi :
    Tendsto (fun x => sin x / x) (𝓝[>] 0) (𝓝 1) := by
  have h_deriv : HasDerivAt sin 1 0 := by
    have := hasDerivAt_sin 0; rwa [cos_zero] at this
  have h_limit := h_deriv.tendsto_slope_zero_right
  have h_eq : ∀ᶠ t in 𝓝[>] 0, t⁻¹ • (sin (0 + t) - sin 0) = sin t / t := by
    filter_upwards with t
    simp [sin_zero, smul_eq_mul, div_eq_mul_inv, mul_comm]
  exact h_limit.congr' h_eq

lemma one_over_pi_greatest (a : ℝ) (ha : ∀ x ∈ Icc 0 π, a * x * (π - x) ≤ sin x) :
    a ≤ 1 / π := by
  have key : ∀ x ∈ Ioo 0 π, a ≤ sin x / (x * (π - x)) := by
    intro x hx
    have hx_mem : x ∈ Icc 0 π := Ioo_subset_Icc_self hx
    have ha_x := ha x hx_mem
    have pos : 0 < x * (π - x) := mul_pos hx.1 (sub_pos.mpr hx.2)
    rw [mul_assoc] at ha_x
    calc a = a * (x * (π - x)) / (x * (π - x)) := by simp [pos.ne']
         _ ≤ sin x / (x * (π - x)) := by gcongr
  let f := fun x => sin x / (x * (π - x))
  have h_lim : Tendsto f (𝓝[>] 0) (𝓝 (1 / π)) := by
    have h_eq : ∀ᶠ x in 𝓝[>] 0, f x = (sin x / x) * (1 / (π - x)) := by
      rw [eventually_nhdsWithin_iff]
      apply eventually_of_mem (Ioo_mem_nhds (by linarith : (-1:ℝ) < 0) pi_pos)
      intro x hx hx_pos
      simp [f]; field_simp
    rw [tendsto_congr' h_eq]
    conv_rhs => rw [← one_mul (1 / π)]
    apply Tendsto.mul
    · exact tendsto_sin_div_x_nhdsWithin_Ioi
    · have h_sub : Tendsto (fun x : ℝ => π - x) (𝓝[>] 0) (𝓝 (π - 0)) := by
        apply Tendsto.sub tendsto_const_nhds
        exact Tendsto.mono_left tendsto_id nhdsWithin_le_nhds
      simp at h_sub
      have h_inv : Tendsto (fun x => (π - x)⁻¹) (𝓝[>] 0) (𝓝 π⁻¹) := by
        apply Tendsto.inv₀ h_sub pi_ne_zero
      simp_rw [one_div] at h_inv ⊢
      exact h_inv
  have h_eventually : ∀ᶠ x in 𝓝[>] 0, a ≤ f x := by
    rw [eventually_nhdsWithin_iff]
    apply eventually_of_mem (Ioo_mem_nhds (by linarith : (-1:ℝ) < 0) pi_pos)
    intro x hx hx_pos
    apply key; constructor; exact hx_pos; exact hx.2
  exact ge_of_tendsto h_lim h_eventually

lemma four_over_pi_sq_least (b : ℝ) (hb : ∀ x ∈ Icc 0 π, b * x * (π - x) ≥ sin x) :
    4 / π ^ 2 ≤ b := by
  have h_mem : π / 2 ∈ Icc 0 π := ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  specialize hb (π / 2) h_mem
  rw [sin_pi_div_two] at hb
  field_simp
  nlinarith [sq_nonneg π]

theorem putnam_2025_a2 :
  IsGreatest {a : ℝ | ∀ x ∈ Icc 0 π, a * x * (π - x) ≤ sin x} (1 / π) ∧
  IsLeast {b : ℝ | ∀ x ∈ Icc 0 π, b * x * (π - x) ≥ sin x} (4 / π ^ 2) :=
  ⟨⟨sin_ge_parabola_scaled, one_over_pi_greatest⟩,
   ⟨sin_le_parabola_scaled, four_over_pi_sq_least⟩⟩