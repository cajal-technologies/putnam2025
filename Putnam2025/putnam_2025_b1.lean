import Mathlib
set_option maxHeartbeats 4000000
open EuclideanGeometry Affine Simplex Metric Set FiniteDimensional
abbrev Plane := EuclideanSpace ℝ (Fin 2)
private lemma norm_eq_of_smul_add {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (u w : V) (a b : ℝ) (h : ‖u + a • w‖ = ‖u + b • w‖) (hab : a ≠ b) :
    (a + b) * ‖w‖ ^ 2 + 2 * @inner ℝ _ _ u w = 0 := by
  have h2 : ‖u + a • w‖ ^ 2 = ‖u + b • w‖ ^ 2 := by rw [h]
  rw [norm_add_sq_real, norm_add_sq_real] at h2
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right] at h2
  have key : (a - b) * ((a + b) * ‖w‖ ^ 2 + 2 * @inner ℝ _ _ u w) = 0 := by linarith
  exact (mul_eq_zero.mp key).resolve_left (sub_ne_zero.mpr hab)
private lemma sphere_to_norm (a : ℝ) (v p₀ X : Plane) (r : ℝ)
    (hp : a • v +ᵥ p₀ ∈ Metric.sphere X r) : ‖(p₀ - X) + a • v‖ = r := by
  rw [Metric.mem_sphere, dist_eq_norm] at hp
  convert hp using 1; congr 1; simp [vadd_eq_add]; abel
private lemma not_collinear_of_sphere {p q s X : Plane} {r : ℝ}
    (hp : p ∈ Metric.sphere X r) (hq : q ∈ Metric.sphere X r)
    (hs : s ∈ Metric.sphere X r)
    (hpq : p ≠ q) (hqs : q ≠ s) (hps : p ≠ s) :
    ¬Collinear ℝ ({p, q, s} : Set Plane) := by
  intro hcol
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
  obtain ⟨p₀, v, hv⟩ := hcol
  obtain ⟨a, rfl⟩ := hv p (Set.mem_insert _ _)
  obtain ⟨b, rfl⟩ := hv q (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  obtain ⟨c, rfl⟩ := hv s (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
  set u := p₀ - X
  have ha := sphere_to_norm a v p₀ X r hp
  have hb := sphere_to_norm b v p₀ X r hq
  have hc := sphere_to_norm c v p₀ X r hs
  have eq1 := norm_eq_of_smul_add u v a b (by rw [ha, hb]) (fun h => hpq (by rw [h]))
  have eq2 := norm_eq_of_smul_add u v a c (by rw [ha, hc]) (fun h => hps (by rw [h]))
  have : (b - c) * ‖v‖ ^ 2 = 0 := by linarith
  exact (mul_eq_zero.mp this).elim (fun h => hqs (by rw [sub_eq_zero.mp h]))
    (fun h => hpq (by simp [show v = 0 from by rwa [sq_eq_zero_iff, norm_eq_zero] at h]))
lemma at_most_two_exceptions :
  ∀ (c : Plane → Bool) (X : Plane) (r : ℝ),
  (∀ t : Triangle ℝ Plane,
    c (t.points 0) = c (t.points 1) →
    c (t.points 0) = c (t.points 2) →
    c (t.points 0) = c (circumcenter t)) →
  ∀ (p q s : Plane),
    p ∈ sphere X r → q ∈ sphere X r → s ∈ sphere X r →
    p ≠ q → q ≠ s → p ≠ s →
    c p ≠ c X → c q ≠ c X → c s ≠ c X → False := by
  intro c X r hc p q s hp hq hs hpq hqs hps hcp hcq hcs
  have cpq : c p = c q := by cases hp' : c p <;> cases hq' : c q <;> simp_all
  have cps : c p = c s := by cases hp' : c p <;> cases hs' : c s <;> simp_all
  have hindep : AffineIndependent ℝ ![p, q, s] := by
    rw [affineIndependent_iff_not_collinear_set]
    exact not_collinear_of_sphere hp hq hs hpq hqs hps
  let t : Triangle ℝ Plane := ⟨![p, q, s], hindep⟩
  have hspan : X ∈ affineSpan ℝ (range t.points) := by
    have : affineSpan ℝ (range t.points) = ⊤ := by
      rw [hindep.affineSpan_eq_top_iff_card_eq_finrank_add_one]
      simp [Fintype.card_fin, finrank_euclideanSpace]
    rw [this]; trivial
  have hdist : ∀ i : Fin 3, dist (t.points i) X = r := by
    intro i
    have : ∀ x ∈ range (![p,q,s] : Fin 3 → Plane), dist x X = r := by
      intro x hx; obtain ⟨j, rfl⟩ := hx
      exact Metric.mem_sphere.mp
        (by match j with | ⟨0,_⟩ => exact hp | ⟨1,_⟩ => exact hq | ⟨2,_⟩ => exact hs)
    exact this _ (mem_range_self i)
  have hcirc : X = circumcenter t := eq_circumcenter_of_dist_eq t hspan hdist
  have hfinal := hc t cpq cps
  rw [hcirc] at hcp
  exact hcp hfinal


-- Perpendicular vector in 2D
private noncomputable def perp_plane (v : Plane) : Plane :=
  (WithLp.equiv 2 _).symm ![-(v 1), v 0]
private lemma ortho_perp_plane (v : Plane) : @inner ℝ _ _ v (perp_plane v) = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [perp_plane, WithLp.equiv]; ring
private lemma norm_perp_plane (v : Plane) : ‖perp_plane v‖ = ‖v‖ := by
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]; congr 1
  rw [Fin.sum_univ_two, Fin.sum_univ_two]; simp [perp_plane, WithLp.equiv]; ring
private lemma norm_combo_add_plane (v : Plane) (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) :
    ‖a • v + b • perp_plane v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_add_sq_real]
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [real_inner_smul_left, real_inner_smul_right, ortho_perp_plane, norm_perp_plane]
  nlinarith [sq_nonneg ‖v‖]
private lemma norm_combo_sub_plane (v : Plane) (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) :
    ‖a • v - b • perp_plane v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real]
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [real_inner_smul_left, real_inner_smul_right, ortho_perp_plane, norm_perp_plane]
  nlinarith [sq_nonneg ‖v‖]
private lemma coeff_sq_plane : (1/2 : ℝ) ^ 2 + (Real.sqrt 3 / 2) ^ 2 = 1 := by
  nlinarith [Real.sq_sqrt (by norm_num : (3:ℝ) ≥ 0)]
private lemma neg_coeff_sq_plane : (-1/2 : ℝ) ^ 2 + (Real.sqrt 3 / 2) ^ 2 = 1 := by
  nlinarith [Real.sq_sqrt (by norm_num : (3:ℝ) ≥ 0)]
private lemma half_sub_v_plane (v : Plane) : (1/2 : ℝ) • v - v = (-1/2 : ℝ) • v := by module

-- Two circles of equal radius d centered at A,B with dist A B = d
-- intersect at two distinct points, both different from A and B.
lemma equilateral_intersection :
  ∀ (A B : Plane),
  A ≠ B →
  ∃ (U V : Plane),
    U ≠ V ∧
    U ∈ sphere A (dist A B) ∧ U ∈ sphere B (dist A B) ∧
    V ∈ sphere A (dist A B) ∧ V ∈ sphere B (dist A B) ∧
    U ≠ A ∧ U ≠ B ∧ V ≠ A ∧ V ≠ B ∧
    dist U V = Real.sqrt 3 * dist A B := by
  intro A B hAB
  set v := B - A with hv_def
  set w := perp_plane v with hw_def
  set s3 := Real.sqrt 3 / 2 with hs3_def
  set U := A + (1/2 : ℝ) • v + s3 • w
  set V := A + (1/2 : ℝ) • v - s3 • w
  have hd_pos : 0 < dist A B := dist_pos.mpr hAB
  have hdist_v : dist A B = ‖v‖ := by rw [dist_comm, dist_eq_norm]
  have hUA : U ∈ sphere A (dist A B) := by
    rw [Metric.mem_sphere, dist_eq_norm, show U - A = (1/2 : ℝ) • v + s3 • w by simp [U]; abel]
    rw [hdist_v, hw_def, norm_combo_add_plane v (1/2) s3 coeff_sq_plane]
  have hUB : U ∈ sphere B (dist A B) := by
    rw [Metric.mem_sphere, dist_eq_norm, show U - B = (1/2 : ℝ) • v + s3 • w - v by simp [U, v]; abel]
    rw [show (1/2 : ℝ) • v + s3 • w - v = ((1/2 : ℝ) • v - v) + s3 • w by abel,
        half_sub_v_plane, hdist_v, hw_def, norm_combo_add_plane v (-1/2) s3 neg_coeff_sq_plane]
  have hVA : V ∈ sphere A (dist A B) := by
    rw [Metric.mem_sphere, dist_eq_norm, show V - A = (1/2 : ℝ) • v - s3 • w by simp [V]; abel]
    rw [hdist_v, hw_def, norm_combo_sub_plane v (1/2) s3 coeff_sq_plane]
  have hVB : V ∈ sphere B (dist A B) := by
    rw [Metric.mem_sphere, dist_eq_norm, show V - B = (1/2 : ℝ) • v - s3 • w - v by simp [V, v]; abel]
    rw [show (1/2 : ℝ) • v - s3 • w - v = ((1/2 : ℝ) • v - v) - s3 • w by abel,
        half_sub_v_plane, hdist_v, hw_def, norm_combo_sub_plane v (-1/2) s3 neg_coeff_sq_plane]
  have key : U - V = (2 * s3) • w := by
    rw [two_mul, add_smul]; simp [U, V]
  have hUV : U ≠ V := by
    intro h
    have h1 : (2 * s3) • w = 0 := by rw [← key, sub_eq_zero.mpr h]
    have hw_ne : w ≠ 0 := by
      intro hw0
      have : 0 < ‖v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hAB.symm)
      rw [← norm_perp_plane v, show perp_plane v = w from hw_def.symm, hw0, norm_zero] at this
      exact lt_irrefl 0 this
    exact absurd ((smul_eq_zero.mp h1).resolve_right hw_ne) (by rw [hs3_def]; positivity)
  have hdistUV : dist U V = Real.sqrt 3 * dist A B := by
    rw [dist_eq_norm, key, norm_smul, Real.norm_eq_abs, hs3_def,
        show 2 * (Real.sqrt 3 / 2) = Real.sqrt 3 by ring,
        abs_of_pos (Real.sqrt_pos.mpr (by norm_num : (3:ℝ) > 0)),
        hw_def, norm_perp_plane]
    congr 1; linarith
  exact ⟨U, V, hUV,
    hUA, hUB, hVA, hVB,
    fun h => by rw [Metric.mem_sphere, h, dist_self] at hUA; linarith,
    fun h => by rw [Metric.mem_sphere, h, dist_self] at hUB; linarith,
    fun h => by rw [Metric.mem_sphere, h, dist_self] at hVA; linarith,
    fun h => by rw [Metric.mem_sphere, h, dist_self] at hVB; linarith,
    hdistUV⟩

-- Mixed case: given the equilateral config, there exists X on
-- circle(A,d)∩circle(U,d) with X∉{B,U,A}.
lemma mixed_case_point_X :
  ∀ (A B U : Plane),
  A ≠ B →
  U ∈ sphere A (dist A B) → U ∈ sphere B (dist A B) →
  U ≠ A → U ≠ B →
  ∃ (X : Plane),
    X ∈ sphere A (dist A B) ∧
    X ∈ sphere U (dist A B) ∧
    X ≠ B ∧ X ≠ U ∧ X ≠ A := by
  intro A B U hAB hUA hUB hUneA hUneB
  have h_radius : dist A U = dist A B := by
    rw [dist_comm]; exact Metric.mem_sphere.mp hUA
  obtain ⟨P, Q, hPQ, hPA, hPU, hQA, hQU, hPneA, hPneU, hQneA, hQneU, _⟩ :=
    equilateral_intersection A U hUneA.symm
  rw [h_radius] at hPA hPU hQA hQU
  by_cases hPB : P = B
  · exact ⟨Q, hQA, hQU, fun h => hPQ (hPB.trans h.symm), hQneU, hQneA⟩
  · exact ⟨P, hPA, hPU, hPB, hPneU, hPneA⟩

private lemma norm_sq_combo (v : Plane) (a b : ℝ) :
    ‖a • v + b • perp_plane v‖ ^ 2 = (a ^ 2 + b ^ 2) * ‖v‖ ^ 2 := by
  rw [norm_add_sq_real]
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [real_inner_smul_left, real_inner_smul_right, ortho_perp_plane, norm_perp_plane]; ring
private lemma norm_sq_combo_sub (v : Plane) (a b : ℝ) :
    ‖a • v - b • perp_plane v‖ ^ 2 = (a ^ 2 + b ^ 2) * ‖v‖ ^ 2 := by
  rw [norm_sub_sq_real]
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [real_inner_smul_left, real_inner_smul_right, ortho_perp_plane, norm_perp_plane]; ring
private lemma perp_ne_zero {v : Plane} (hv : v ≠ 0) : perp_plane v ≠ 0 := by
  intro h; have : ‖perp_plane v‖ = 0 := by rw [h, norm_zero]
  rw [norm_perp_plane] at this; exact hv (norm_eq_zero.mp this)
-- Mixed case: given A,U,V,X on the lattice, there exist P,Q on
-- circle(U,d)∩circle(V,R) with P,Q∉{A,X} and U,P,Q distinct,
-- where R = dist V U > 0. U is also on circle(V,R).
lemma mixed_case_points_PQ :
  ∀ (A U V X : Plane),
  A ≠ U → A ≠ V → U ≠ V →
  X ≠ A →
  X ∈ sphere U (dist A U) →
  dist A U > 0 →
  dist A U < 2 * dist V U →
  dist A V ≠ dist V U →
  dist X V ≠ dist V U →
  ∃ (P Q : Plane) (R : ℝ),
    R > 0 ∧
    U ∈ sphere V R ∧
    P ∈ sphere U (dist A U) ∧ P ∈ sphere V R ∧
    Q ∈ sphere U (dist A U) ∧ Q ∈ sphere V R ∧
    P ≠ Q ∧ U ≠ P ∧ U ≠ Q ∧
    P ≠ A ∧ P ≠ X ∧ Q ≠ A ∧ Q ≠ X := by
  intro A U V X hAU hAV hUV hXA hXU hd_pos h_inter h_Aexcl h_Xexcl
  set r1 := dist A U with hr1_def
  set D := dist V U with hD_def
  set w := V - U with hw_def
  have hD_pos : D > 0 := dist_pos.mpr hUV.symm
  have hD_ne : D ≠ 0 := ne_of_gt hD_pos
  have hw_norm : ‖w‖ = D := by rw [hD_def, dist_comm, dist_eq_norm, norm_sub_rev]
  set wp := perp_plane w with hwp_def
  have hw_ne : w ≠ 0 := by intro h; rw [h, norm_zero] at hw_norm; exact hD_ne hw_norm.symm
  have hwp_ne : wp ≠ 0 := perp_ne_zero hw_ne
  set a := r1 ^ 2 / (2 * D) with ha_def
  have h_sq_pos : r1 ^ 2 - a ^ 2 > 0 := by
    rw [ha_def]; field_simp; simp only [zero_mul]
    apply mul_pos (sq_pos_of_pos hd_pos); nlinarith [sq_nonneg (2 * D - r1)]
  set h := Real.sqrt (r1 ^ 2 - a ^ 2) with hh_def
  have hh_pos : h > 0 := Real.sqrt_pos.mpr h_sq_pos
  have hh_ne : h ≠ 0 := ne_of_gt hh_pos
  have pyth1 : a ^ 2 + h ^ 2 = r1 ^ 2 := by
    rw [hh_def, Real.sq_sqrt (le_of_lt h_sq_pos)]; ring
  have pyth2 : (a - D) ^ 2 + h ^ 2 = D ^ 2 := by
    rw [hh_def, Real.sq_sqrt (le_of_lt h_sq_pos)]
    rw [ha_def]; field_simp; nlinarith
  set P := U + (a / D) • w + (h / D) • wp
  set Q := U + (a / D) • w - (h / D) • wp
  use P, Q, D
  have hU_VD : U ∈ sphere V D := by rw [Metric.mem_sphere, dist_comm]
  have hPU_eq : P - U = (a / D) • w + (h / D) • wp := by simp [P]; abel
  have hQU_eq : Q - U = (a / D) • w - (h / D) • wp := by simp [Q]; abel
  have hPV_eq : P - V = ((a - D) / D) • w + (h / D) • wp := by
    have : P - V = (P - U) - (V - U) := by abel
    rw [this, hPU_eq, hw_def]
    rw [show (a / D) • w + (h / D) • wp - w = ((a / D) - 1) • w + (h / D) • wp by
      rw [sub_smul, one_smul]; abel]
    congr 1; rw [sub_div, div_self hD_ne]
  have hQV_eq : Q - V = ((a - D) / D) • w - (h / D) • wp := by
    have : Q - V = (Q - U) - (V - U) := by abel
    rw [this, hQU_eq, hw_def]
    rw [show (a / D) • w - (h / D) • wp - w = ((a / D) - 1) • w - (h / D) • wp by
      rw [sub_smul, one_smul]; abel]
    congr 1; rw [sub_div, div_self hD_ne]
  have hPU_dist : dist P U = r1 := by
    rw [dist_eq_norm, hPU_eq, ← sq_eq_sq₀ (norm_nonneg _) (by positivity : (0 : ℝ) ≤ r1)]
    rw [norm_sq_combo w (a / D) (h / D), hw_norm]; field_simp; nlinarith
  have hQU_dist : dist Q U = r1 := by
    rw [dist_eq_norm, hQU_eq, ← sq_eq_sq₀ (norm_nonneg _) (by positivity : (0 : ℝ) ≤ r1)]
    rw [norm_sq_combo_sub w (a / D) (h / D), hw_norm]; field_simp; nlinarith
  have hPV_dist : dist P V = D := by
    rw [dist_eq_norm, hPV_eq, ← sq_eq_sq₀ (norm_nonneg _) (by positivity : (0 : ℝ) ≤ D)]
    rw [norm_sq_combo w ((a - D) / D) (h / D), hw_norm]; field_simp; nlinarith
  have hQV_dist : dist Q V = D := by
    rw [dist_eq_norm, hQV_eq, ← sq_eq_sq₀ (norm_nonneg _) (by positivity : (0 : ℝ) ≤ D)]
    rw [norm_sq_combo_sub w ((a - D) / D) (h / D), hw_norm]; field_simp; nlinarith
  refine ⟨hD_pos, hU_VD,
    Metric.mem_sphere.mpr hPU_dist, Metric.mem_sphere.mpr hPV_dist,
    Metric.mem_sphere.mpr hQU_dist, Metric.mem_sphere.mpr hQV_dist,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hPQ
    have h1 : P - Q = (2 * (h / D)) • wp := by
      have : P - Q = (P - U) - (Q - U) := by abel
      rw [this, hPU_eq, hQU_eq]
      rw [show ((a / D) • w + (h / D) • wp) - ((a / D) • w - (h / D) • wp) =
        (2 * (h / D)) • wp by rw [two_mul, add_smul]; abel]
    rw [sub_eq_zero.mpr hPQ] at h1
    cases smul_eq_zero.mp h1.symm with
    | inl h_coeff => linarith [div_pos hh_pos hD_pos]
    | inr h_vec => exact hwp_ne h_vec
  · intro hUP; have : 0 < dist P U := by rw [hPU_dist]; exact hd_pos
    rw [← hUP, dist_self] at this; exact lt_irrefl 0 this
  · intro hUQ; have : 0 < dist Q U := by rw [hQU_dist]; exact hd_pos
    rw [← hUQ, dist_self] at this; exact lt_irrefl 0 this
  · intro hPA; rw [hPA] at hPV_dist; exact h_Aexcl (hPV_dist ▸ rfl)
  · intro hPX; rw [hPX] at hPV_dist; exact h_Xexcl (hPV_dist ▸ rfl)
  · intro hQA; rw [hQA] at hQV_dist; exact h_Aexcl (hQV_dist ▸ rfl)
  · intro hQX; rw [hQX] at hQV_dist; exact h_Xexcl (hQV_dist ▸ rfl)

private lemma parseval_2d (x u : Plane) :
    @inner ℝ _ _ x u ^ 2 + @inner ℝ _ _ x (perp_plane u) ^ 2 =
    @inner ℝ _ _ x x * @inner ℝ _ _ u u := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two]
  simp [perp_plane, WithLp.equiv]; ring
private lemma mixed_parseval_2d (x u v : Plane) :
    @inner ℝ _ _ x u * @inner ℝ _ _ v u +
    @inner ℝ _ _ x (perp_plane u) * @inner ℝ _ _ v (perp_plane u) =
    @inner ℝ _ _ x v * @inner ℝ _ _ u u := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two]
  simp [perp_plane, WithLp.equiv]; ring
private lemma no_equidistant_2d (A P Q R : Plane) (d : ℝ) (hd : d > 0)
    (hP : dist P A = d) (hQ : dist Q A = d) (hR : dist R A = d)
    (hPQ : dist P Q = d) (hQR : dist Q R = Real.sqrt 3 * d) :
    dist P R ≠ Real.sqrt 3 * d := by
  intro h_eq
  set p := P - A; set q := Q - A; set r := R - A
  have np : ‖p‖ = d := by rw [← dist_eq_norm]; exact hP
  have nq : ‖q‖ = d := by rw [← dist_eq_norm]; exact hQ
  have nr : ‖r‖ = d := by rw [← dist_eq_norm]; exact hR
  have npq : ‖p - q‖ = d := by
    have : p - q = P - Q := by simp [p, q]
    rw [this, ← dist_eq_norm]; exact hPQ
  have nqr : ‖q - r‖ = Real.sqrt 3 * d := by
    have : q - r = Q - R := by simp [q, r]
    rw [this, ← dist_eq_norm]; exact hQR
  have npr : ‖p - r‖ = Real.sqrt 3 * d := by
    have : p - r = P - R := by simp [p, r]
    rw [this, ← dist_eq_norm]; exact h_eq
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num : (3:ℝ) ≥ 0)
  have ipq : @inner ℝ _ _ p q = d ^ 2 / 2 := by
    have := norm_sub_sq_real p q; rw [npq, np, nq] at this; linarith
  have iqr : @inner ℝ _ _ q r = -(d ^ 2 / 2) := by
    have := norm_sub_sq_real q r; rw [nqr, nq, nr] at this; nlinarith [hsq3]
  have ipr : @inner ℝ _ _ p r = -(d ^ 2 / 2) := by
    have := norm_sub_sq_real p r; rw [npr, np, nr] at this; nlinarith [hsq3]
  -- 2D Parseval: ⟨x,u⟩² + ⟨x,perp(u)⟩² = ‖x‖²‖u‖²
  set α := @inner ℝ _ _ p (perp_plane q)
  set β := @inner ℝ _ _ r (perp_plane q)
  have hα2 : α ^ 2 = 3 * d ^ 4 / 4 := by
    have h1 := parseval_2d p q
    rw [ipq, real_inner_self_eq_norm_sq, np, real_inner_self_eq_norm_sq, nq] at h1; nlinarith
  have hβ2 : β ^ 2 = 3 * d ^ 4 / 4 := by
    have h1 := parseval_2d r q
    rw [show @inner ℝ _ _ r q = @inner ℝ _ _ q r from real_inner_comm q r, iqr,
        real_inner_self_eq_norm_sq, nr, real_inner_self_eq_norm_sq, nq] at h1; nlinarith
  have hαβ : α * β = -(d ^ 4 / 4) := by
    have h1 := mixed_parseval_2d p q r
    rw [ipq, show @inner ℝ _ _ r q = @inner ℝ _ _ q r from real_inner_comm q r, iqr,
        ipr, real_inner_self_eq_norm_sq, nq] at h1; nlinarith
  have h1 : α ^ 2 * β ^ 2 = 9 * d ^ 8 / 16 := by rw [hα2, hβ2]; ring
  have h2 : (α * β) ^ 2 = d ^ 8 / 16 := by rw [hαβ]; ring
  have h3 : (α * β) ^ 2 = α ^ 2 * β ^ 2 := by ring
  linarith [pow_pos hd 8]

theorem putnam_2025_b1 (c : Plane → Bool)
  (hc : ∀ t : Triangle ℝ Plane,
    c (t.points 0) = c (t.points 1) →
    c (t.points 0) = c (t.points 2) →
    c (t.points 0) = c (circumcenter t)) :
  ∃ c0 : Bool, ∀ A, c A = c0 := by
  by_contra h_not_mono
  push_neg at h_not_mono
  obtain ⟨A, hA⟩ := h_not_mono true
  obtain ⟨B, hB⟩ := h_not_mono false
  simp only [Bool.not_eq_true, Bool.not_eq_false] at hA hB
  have hAB : A ≠ B := by intro h; subst h; rw [hA] at hB; cases hB
  obtain ⟨U, V, hUV, hUA, hUB, hVA, hVB, hUneA, hUneB, hVneA, hVneB, hdistUV⟩ :=
    equilateral_intersection A B hAB
  have hd : dist A B > 0 := dist_pos.mpr hAB
  --
  cases hcU : c U <;> cases hcV : c V
  --
  case false.false =>
    exact at_most_two_exceptions c B (dist A B) hc A U V
      (Metric.mem_sphere.mpr rfl) hUB hVB
      (Ne.symm hUneA) hUV (Ne.symm hVneA)
      (by simp [hA, hB]) (by simp [hcU, hB]) (by simp [hcV, hB])
  --
  case true.false =>
    obtain ⟨X, hXA, hXU, hXneB, hXneU, hXneA⟩ :=
      mixed_case_point_X A B U hAB hUA hUB hUneA hUneB
    have hdAU : dist A U = dist A B := by
      rw [dist_comm]; exact Metric.mem_sphere.mp hUA
    have hcX : c X = false := by
      by_contra hcX_ne
      have hcX_true : c X = true := by cases hx : c X <;> simp_all
      exact at_most_two_exceptions c A (dist A B) hc B U X
        (by rw [Metric.mem_sphere, dist_comm]) hUA hXA
        hUneB.symm hXneU.symm hXneB.symm
        (by simp [hB, hA]) (by simp [hcU, hA]) (by simp [hcX_true, hA])
    have hXU_sphere : X ∈ sphere U (dist A U) := by rwa [hdAU]
    have hdAU_pos : dist A U > 0 := dist_pos.mpr (Ne.symm hUneA)
    have hdAV : dist A V = dist A B := by rw [dist_comm]; exact Metric.mem_sphere.mp hVA
    have h_inter : dist A U < 2 * dist V U := by
      rw [hdAU, dist_comm V U, hdistUV]
      have h1 : 1 < Real.sqrt 3 := by
        rw [show (1:ℝ) = Real.sqrt 1 from (Real.sqrt_one).symm]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      nlinarith
    have h_Aexcl : dist A V ≠ dist V U := by
      rw [hdAV, dist_comm V U, hdistUV]; intro h
      have hsq : Real.sqrt 3 = 1 := by nlinarith
      have : (3:ℝ) = (Real.sqrt 3) ^ 2 := (Real.sq_sqrt (by norm_num : (3:ℝ) ≥ 0)).symm
      linarith [show (Real.sqrt 3) ^ 2 = 1 from by rw [hsq]; ring]
    have h_Xexcl : dist X V ≠ dist V U := by
      rw [dist_comm V U, hdistUV]
      exact no_equidistant_2d A X U V (dist A B) hd
        (Metric.mem_sphere.mp hXA) (Metric.mem_sphere.mp hUA) (Metric.mem_sphere.mp hVA)
        (Metric.mem_sphere.mp hXU) hdistUV
    obtain ⟨P, Q, R, hR, hU_VR, hPU, hPV, hQU, hQV, hPQ, hUP, hUQ, hPneA, hPneX, hQneA, hQneX⟩ :=
      mixed_case_points_PQ A U V X (Ne.symm hUneA) (Ne.symm hVneA) hUV hXneA hXU_sphere hdAU_pos h_inter h_Aexcl h_Xexcl
    have hA_on_U : A ∈ sphere U (dist A U) := by
      rw [Metric.mem_sphere, dist_comm]
    have hcP : c P = true := by
      by_contra hcP_ne
      have hcP_false : c P = false := by cases hx : c P <;> simp_all
      exact at_most_two_exceptions c U (dist A U) hc A X P
        hA_on_U hXU_sphere hPU
        hXneA.symm hPneX.symm hPneA.symm
        (by simp [hA, hcU]) (by simp [hcX, hcU]) (by simp [hcP_false, hcU])
    have hcQ : c Q = true := by
      by_contra hcQ_ne
      have hcQ_false : c Q = false := by cases hx : c Q <;> simp_all
      exact at_most_two_exceptions c U (dist A U) hc A X Q
        hA_on_U hXU_sphere hQU
        hXneA.symm hQneX.symm hQneA.symm
        (by simp [hA, hcU]) (by simp [hcX, hcU]) (by simp [hcQ_false, hcU])
    exact at_most_two_exceptions c V R hc U P Q
      hU_VR hPV hQV
      hUP hPQ hUQ
      (by simp [hcU, hcV]) (by simp [hcP, hcV]) (by simp [hcQ, hcV])
  --
  case false.true =>
    obtain ⟨X, hXA, hXV, hXneB, hXneV, hXneA⟩ := mixed_case_point_X A B V hAB hVA hVB hVneA hVneB
    have hdAV : dist A V = dist A B := by rw [dist_comm]; exact Metric.mem_sphere.mp hVA
    have hcX : c X = false := by
      by_contra hcX_ne
      have hcX_true : c X = true := by cases hx : c X <;> simp_all
      exact at_most_two_exceptions c A (dist A B) hc B V X
        (by rw [Metric.mem_sphere, dist_comm]) hVA hXA
        hVneB.symm hXneV.symm hXneB.symm
        (by simp [hB, hA]) (by simp [hcV, hA]) (by simp [hcX_true, hA])
    have hXV_sphere : X ∈ sphere V (dist A V) := by rwa [hdAV]
    have hdAV_pos : dist A V > 0 := dist_pos.mpr (Ne.symm hVneA)
    have hdAU' : dist A U = dist A B := by rw [dist_comm]; exact Metric.mem_sphere.mp hUA
    have h_inter' : dist A V < 2 * dist U V := by
      rw [hdAV, hdistUV]
      have h1 : 1 < Real.sqrt 3 := by
        rw [show (1:ℝ) = Real.sqrt 1 from (Real.sqrt_one).symm]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      nlinarith
    have h_Aexcl' : dist A U ≠ dist U V := by
      rw [hdAU', hdistUV]; intro h
      have hsq : Real.sqrt 3 = 1 := by nlinarith
      have : (3:ℝ) = (Real.sqrt 3) ^ 2 := (Real.sq_sqrt (by norm_num : (3:ℝ) ≥ 0)).symm
      linarith [show (Real.sqrt 3) ^ 2 = 1 from by rw [hsq]; ring]
    have h_Xexcl' : dist X U ≠ dist U V := by
      rw [hdistUV]
      exact no_equidistant_2d A X V U (dist A B) hd
        (Metric.mem_sphere.mp hXA) (Metric.mem_sphere.mp hVA) (Metric.mem_sphere.mp hUA)
        (Metric.mem_sphere.mp hXV) (by rw [dist_comm]; exact hdistUV)
    obtain ⟨P, Q, R, hR, hV_UR, hPV, hPU, hQV, hQU, hPQ, hVP, hVQ, hPneA, hPneX, hQneA, hQneX⟩ :=
      mixed_case_points_PQ A V U X (Ne.symm hVneA) (Ne.symm hUneA) hUV.symm hXneA hXV_sphere hdAV_pos h_inter' h_Aexcl' h_Xexcl'
    have hA_on_V : A ∈ sphere V (dist A V) := by rw [Metric.mem_sphere, dist_comm]
    have hcP : c P = true := by
      by_contra hcP_ne
      have hcP_false : c P = false := by cases hx : c P <;> simp_all
      exact at_most_two_exceptions c V (dist A V) hc A X P
        hA_on_V hXV_sphere hPV hXneA.symm hPneX.symm hPneA.symm
        (by simp [hA, hcV]) (by simp [hcX, hcV]) (by simp [hcP_false, hcV])
    have hcQ : c Q = true := by
      by_contra hcQ_ne
      have hcQ_false : c Q = false := by cases hx : c Q <;> simp_all
      exact at_most_two_exceptions c V (dist A V) hc A X Q
        hA_on_V hXV_sphere hQV hXneA.symm hQneX.symm hQneA.symm
        (by simp [hA, hcV]) (by simp [hcX, hcV]) (by simp [hcQ_false, hcV])
    exact at_most_two_exceptions c U R hc V P Q
      hV_UR hPU hQU hVP hPQ hVQ
      (by simp [hcV, hcU]) (by simp [hcP, hcU]) (by simp [hcQ, hcU])
  --
  case true.true =>
    exact at_most_two_exceptions c A (dist A B) hc B U V
      (Metric.mem_sphere.mpr (dist_comm B A)) hUA hVA
      (Ne.symm hUneB) hUV (Ne.symm hVneB)
      (by simp [hB, hA]) (by simp [hcU, hA]) (by simp [hcV, hA])
