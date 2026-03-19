import Mathlib
set_option linter.style.setOption false in
set_option pp.numericTypes true
set_option linter.style.setOption false in
set_option pp.funBinderTypes true
set_option linter.style.setOption false in
set_option linter.style.longLine false in
set_option linter.style.openClassical false in
set_option maxHeartbeats 1600000
open Classical Real
def cyclic_adjacent (i j : Fin 2025) : Prop :=
  |(i : ℤ) - (j : ℤ)| ∈ ({0, 1, 2024} : Set ℤ)

abbrev Vec3 := Fin 3 → ℝ
abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℝ

def dot3 (v w : Vec3) : ℝ := v 0 * w 0 + v 1 * w 1 + v 2 * w 2
def isUnit3 (v : Vec3) : Prop := dot3 v v = 1
def orth3 (v w : Vec3) : Prop := dot3 v w = 0
def proj_matrix (v : Vec3) : Mat3 := Matrix.of fun i j => v i * v j

def IsGoodUnitConfig (u : Fin 2025 → Vec3) : Prop :=
  (∀ i, isUnit3 (u i)) ∧
  (∀ i j, orth3 (u i) (u j) ↔ (i ≠ j ∧ cyclic_adjacent i j)) ∧
  (∀ i j, i ≠ j → u i ≠ u j) ∧
  (∀ i j, i ≠ j → u i ≠ fun k => -(u j k))

noncomputable section
private def T : ℝ := 2 * π * 1013 / 2025
private def R : ℝ := sqrt (1 / (1 - cos T))
private def H : ℝ := sqrt (-cos T / (1 - cos T))
private def U (i : Fin 2025) : Vec3 := ![R * cos (↑i * T), R * sin (↑i * T), H]

private lemma cosT_neg : cos T < 0 := by
  rw [show T = π / 2025 + π from by unfold T; ring]; rw [cos_add_pi]
  linarith [cos_pos_of_mem_Ioo (x := π / 2025) (show π / 2025 ∈ Set.Ioo (-(π / 2)) (π / 2) from
    ⟨by linarith [pi_pos], div_lt_div_of_pos_left pi_pos (by positivity) (by norm_num)⟩)]
private lemma osc_pos : 0 < 1 - cos T := by linarith [cosT_neg]
private lemma ncpos : 0 < -cos T := by linarith [cosT_neg]
private lemma R_ne : R ≠ 0 := sqrt_ne_zero'.mpr (div_pos one_pos osc_pos)
private lemma H_ne : H ≠ 0 := sqrt_ne_zero'.mpr (div_pos ncpos osc_pos)
private lemma R_sq : R ^ 2 = 1 / (1 - cos T) := sq_sqrt (div_nonneg one_pos.le osc_pos.le)
private lemma H_sq : H ^ 2 = -cos T / (1 - cos T) := sq_sqrt (div_nonneg ncpos.le osc_pos.le)
private lemma cop : IsCoprime (2025 : ℤ) (1013 : ℤ) := by rw [Int.isCoprime_iff_gcd_eq_one]; decide

private lemma dot_eq (i j : Fin 2025) :
    dot3 (U i) (U j) = R ^ 2 * cos ((↑i - ↑j : ℝ) * T) + H ^ 2 := by
  unfold dot3 U
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  have : R * cos (↑i * T) * (R * cos (↑j * T)) +
    R * sin (↑i * T) * (R * sin (↑j * T)) =
    R ^ 2 * cos ((↑i - ↑j : ℝ) * T) := by rw [sub_mul, cos_sub]; ring
  linarith
private lemma unit_pf (i : Fin 2025) : isUnit3 (U i) := by
  unfold isUnit3; rw [dot_eq]; simp only [sub_self, zero_mul, cos_zero, R_sq, H_sq]
  have := osc_pos; field_simp; ring
private lemma orth_iff_cos (i j : Fin 2025) :
    orth3 (U i) (U j) ↔ cos ((↑i - ↑j : ℝ) * T) = cos T := by
  unfold orth3; rw [dot_eq, R_sq, H_sq]; have hd := osc_pos
  constructor
  · intro h
    have h' : (cos ((↑i - ↑j : ℝ) * T) - cos T) / (1 - cos T) = 0 := by
      field_simp at h ⊢; linarith
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp h').resolve_right (ne_of_gt hd))
  · intro h; field_simp; rw [h]; ring
private lemma fwd_dir (i j : Fin 2025) (h : cos ((↑i - ↑j : ℝ) * T) = cos T) :
    (i : ℤ) - j ∈ ({0, 1, -1, 2024, -2024} : Set ℤ) := by
  have hsub := cos_sub_cos ((↑i - ↑j : ℝ) * T) T
  rw [sub_eq_zero.mpr h] at hsub
  rcases mul_eq_zero.mp hsub.symm with h1 | h1
  · rcases mul_eq_zero.mp h1 with h2 | h2
    · linarith
    · rw [sin_eq_zero_iff] at h2; obtain ⟨n, hn⟩ := h2
      have key : ((↑i - ↑j : ℤ) + 1) * 1013 = (n : ℤ) * 2025 := by
        have : (↑n : ℝ) * 2025 = ((↑i : ℝ) - ↑j + 1) * 1013 := by
          unfold T at hn; field_simp at hn; nlinarith
        exact_mod_cast this.symm
      have hdvd : (2025 : ℤ) ∣ ((↑i : ℤ) - ↑j + 1) :=
        cop.dvd_of_dvd_mul_right ⟨n, by linarith⟩
      obtain ⟨k, hk⟩ := hdvd
      have : k = 0 ∨ k = 1 := by have := i.is_lt; have := j.is_lt; omega
      rcases this with rfl | rfl <;> simp_all <;> omega
  · rw [sin_eq_zero_iff] at h1; obtain ⟨n, hn⟩ := h1
    have key : ((↑i - ↑j : ℤ) - 1) * 1013 = (n : ℤ) * 2025 := by
      have : (↑n : ℝ) * 2025 = ((↑i : ℝ) - ↑j - 1) * 1013 := by
        unfold T at hn; field_simp at hn; nlinarith
      exact_mod_cast this.symm
    have hdvd : (2025 : ℤ) ∣ ((↑i : ℤ) - ↑j - 1) :=
      cop.dvd_of_dvd_mul_right ⟨n, by linarith⟩
    obtain ⟨k, hk⟩ := hdvd
    have : k = -1 ∨ k = 0 := by have := i.is_lt; have := j.is_lt; omega
    rcases this with rfl | rfl <;> simp_all <;> omega
private lemma bwd_cos (d : ℤ) (hd : d ∈ ({1, -1, 2024, -2024} : Set ℤ)) :
    cos ((d : ℝ) * T) = cos T := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hd
  rcases hd with rfl | rfl | rfl | rfl <;> push_cast
  · simp
  · simp [cos_neg]
  · rw [show (2024 : ℝ) * T = -T + ↑(1013 : ℤ) * (2 * π) from by
      unfold T; push_cast; field_simp; ring]
    rw [cos_add_int_mul_two_pi, cos_neg]
  · rw [show (-2024 : ℝ) * T = T + ↑(-1013 : ℤ) * (2 * π) from by
      unfold T; push_cast; field_simp; ring]
    rw [cos_add_int_mul_two_pi]
private lemma orth_pf (i j : Fin 2025) :
    orth3 (U i) (U j) ↔ (i ≠ j ∧ cyclic_adjacent i j) := by
  rw [orth_iff_cos]
  constructor
  · intro hcos
    have hmem := fwd_dir i j hcos
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    constructor
    · intro heq; rw [heq] at hcos; simp at hcos; linarith [cosT_neg]
    · unfold cyclic_adjacent; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases hmem with h | h | h | h | h <;> simp_all <;> omega
  · rintro ⟨hne, hadj⟩
    unfold cyclic_adjacent at hadj
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hadj
    have hdiff : (↑i - ↑j : ℤ) ∈ ({1, -1, 2024, -2024} : Set ℤ) := by
      rcases hadj with h | h | h
      · exfalso; exact hne (Fin.ext (by exact_mod_cast (abs_eq_zero.mp h |> sub_eq_zero.mp)))
      · rcases abs_eq (show (0:ℤ) ≤ 1 by omega) |>.mp h with h1 | h1
        · simp; left; linarith
        · simp; right; left; linarith
      · rcases abs_eq (show (0:ℤ) ≤ 2024 by omega) |>.mp h with h1 | h1
        · simp; right; right; left; linarith
        · simp; right; right; right; linarith
    rw [show (↑i - ↑j : ℝ) = ((↑i - ↑j : ℤ) : ℝ) from by push_cast; ring]
    exact bwd_cos _ hdiff
private lemma dist_pf (i j : Fin 2025) (hne : i ≠ j) : U i ≠ U j := by
  intro heq
  have h0 : (U i) 0 = (U j) 0 := congr_fun heq 0
  have h1 : (U i) 1 = (U j) 1 := congr_fun heq 1
  unfold U at h0 h1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h0 h1
  have hcos := mul_left_cancel₀ R_ne h0
  have hsin := mul_left_cancel₀ R_ne h1
  have hcd : cos ((↑i : ℝ) * T - (↑j : ℝ) * T) = 1 := by
    rw [cos_sub, hcos, hsin]; linarith [sin_sq_add_cos_sq ((↑j : ℝ) * T)]
  rw [cos_eq_one_iff] at hcd; obtain ⟨k, hk⟩ := hcd
  have key : ((↑i : ℤ) - ↑j) * 1013 = (k : ℤ) * 2025 := by
    have : (↑k : ℝ) * 2025 = ((↑i : ℝ) - ↑j) * 1013 := by
      unfold T at hk; field_simp at hk; nlinarith
    exact_mod_cast this.symm
  have hdvd : (2025 : ℤ) ∣ ((↑i : ℤ) - ↑j) :=
    cop.dvd_of_dvd_mul_right ⟨k, by linarith⟩
  obtain ⟨m, hm⟩ := hdvd
  have : m = 0 := by have := i.is_lt; have := j.is_lt; omega
  exact hne (Fin.ext (by omega))
private lemma neg_pf (i j : Fin 2025) (hne : i ≠ j) : U i ≠ fun k => -(U j k) := by
  intro heq
  have h2 : (U i) 2 = -((U j) 2) := congr_fun heq 2
  unfold U at h2
  simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h2
  exact H_ne (by linarith)

lemma exists_good_unit_config : ∃ u : Fin 2025 → Vec3, IsGoodUnitConfig u :=
  ⟨U, unit_pf, orth_pf, dist_pf, neg_pf⟩

end

noncomputable def u : Fin 2025 → Vec3 := Classical.choose exists_good_unit_config

private lemma u_spec : IsGoodUnitConfig u := Classical.choose_spec exists_good_unit_config

lemma u_is_unit : ∀ i, isUnit3 (u i) := u_spec.1
lemma u_orth_iff : ∀ i j, orth3 (u i) (u j) ↔ (i ≠ j ∧ cyclic_adjacent i j) := u_spec.2.1
lemma u_not_equal : ∀ i j, i ≠ j → u i ≠ u j := u_spec.2.2.1
lemma u_not_neg : ∀ i j, i ≠ j → u i ≠ fun k => -(u j k) := u_spec.2.2.2

noncomputable def A : Fin 2025 → Mat3 := fun i => proj_matrix (u i)

lemma dot3_comm (v w : Vec3) : dot3 v w = dot3 w v := by
  unfold dot3; ring

lemma proj_mul_entry (v w : Vec3) (i j : Fin 3) :
    (proj_matrix v * proj_matrix w) i j = (dot3 v w) * v i * w j := by
  unfold proj_matrix dot3
  simp only [Matrix.mul_apply, Matrix.of_apply]
  rw [Fin.sum_univ_three]; ring

lemma collinear_of_comp_mul (v w : Vec3) (hw : isUnit3 w)
    (h : ∀ i j, v i * w j = w i * v j) (k : Fin 3) :
    v k = (dot3 v w) * w k := by
  unfold isUnit3 dot3 at hw
  have h0' : v k * w 0 * w 0 = w k * v 0 * w 0 := by rw [h k 0]
  have h1' : v k * w 1 * w 1 = w k * v 1 * w 1 := by rw [h k 1]
  have h2' : v k * w 2 * w 2 = w k * v 2 * w 2 := by rw [h k 2]
  have sum_eq : v k * (w 0 * w 0 + w 1 * w 1 + w 2 * w 2) =
                w k * (v 0 * w 0 + v 1 * w 1 + v 2 * w 2) := by
    nlinarith [sq_nonneg (v k), sq_nonneg (w k)]
  rw [hw, mul_one] at sum_eq
  rw [mul_comm]; exact sum_eq

lemma proj_matrix_neg (v : Vec3) : proj_matrix (fun k => -v k) = proj_matrix v := by
  ext i j
  unfold proj_matrix
  simp only [Matrix.of_apply]
  ring

lemma proj_commute_iff (v w : Vec3) (hv : isUnit3 v) (hw : isUnit3 w)
    (h_not_neg : v ≠ fun k => -w k) :
    proj_matrix v * proj_matrix w = proj_matrix w * proj_matrix v ↔
    (orth3 v w ∨ v = w) := by
  constructor
  · intro h
    by_cases h_ortho : orth3 v w
    · exact Or.inl h_ortho
    · right
      have h_comp : ∀ i j, v i * w j = w i * v j := by
        intro i j
        have h1 := congr_fun₂ h i j
        simp only [proj_mul_entry] at h1
        rw [dot3_comm w v] at h1
        unfold orth3 at h_ortho
        have h_nonzero : dot3 v w ≠ 0 := h_ortho
        have : (dot3 v w) * (v i * w j) = (dot3 v w) * (w i * v j) := by
          rw [← mul_assoc, ← mul_assoc]; exact h1
        exact mul_left_cancel₀ h_nonzero this
      have hc : ∀ k, v k = (dot3 v w) * w k := collinear_of_comp_mul v w hw h_comp
      unfold isUnit3 dot3 at hv hw
      have hc_sq : (dot3 v w) ^ 2 = 1 := by
        have : v 0 * v 0 + v 1 * v 1 + v 2 * v 2 = 1 := hv
        rw [hc 0, hc 1, hc 2] at this
        calc (dot3 v w) ^ 2 = (dot3 v w) ^ 2 * (w 0 * w 0 + w 1 * w 1 + w 2 * w 2) := by rw [hw, mul_one]
          _ = 1 := by nlinarith
      rcases sq_eq_one_iff.mp hc_sq with h_one | h_neg_one
      · ext k; rw [hc k, h_one, one_mul]
      · exfalso; apply h_not_neg; ext k; rw [hc k, h_neg_one]; ring
  · intro h_case
    ext i j
    rcases h_case with h_ortho | rfl
    · unfold orth3 at h_ortho
      simp only [proj_mul_entry, h_ortho, zero_mul]
      rw [dot3_comm, h_ortho]; ring
    · rfl

lemma construction_works : ∀ i j, A i * A j = A j * A i ↔ cyclic_adjacent i j := by
  intro i j
  unfold A
  by_cases h : i = j
  · subst h
    simp [cyclic_adjacent]
  · have key : proj_matrix (u i) * proj_matrix (u j) = proj_matrix (u j) * proj_matrix (u i) ↔
               (orth3 (u i) (u j) ∨ u i = u j) :=
      proj_commute_iff (u i) (u j) (u_is_unit i) (u_is_unit j) (u_not_neg i j h)
    rw [key]
    have neq : u i ≠ u j := u_not_equal i j h
    rw [u_orth_iff]
    simp [h, neq]

lemma not_works_for_one : ¬∃ A : Fin 2025 → Matrix (Fin 1) (Fin 1) ℝ,
    ∀ i j, A i * A j = A j * A i ↔ cyclic_adjacent i j := by
  rintro ⟨A, hA⟩
  have h02 : A 0 * A 2 = A 2 * A 0 := by
    ext i j
    fin_cases i; fin_cases j
    simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
               Finset.sum_singleton]
    apply mul_comm
  have : cyclic_adjacent 0 2 := (hA 0 2).mp h02
  revert this; unfold cyclic_adjacent; decide

-- Helpers for 2x2 case
open Matrix

def IsScalar {n : Type*} [DecidableEq n] (M : Matrix n n ℝ) : Prop :=
  ∃ c : ℝ, M = c • (1 : Matrix n n ℝ)

lemma commute_all_of_isScalar {n : Type*} [DecidableEq n] [Fintype n] (A : Matrix n n ℝ)
    (h : IsScalar A) (B : Matrix n n ℝ) : Commute A B := by
  rcases h with ⟨c, rfl⟩
  simp [Commute, SemiconjBy]

lemma eq_linear_combination_of_commute_not_isScalar
    (A B : Matrix (Fin 2) (Fin 2) ℝ)
    (h_not_scalar : ¬ IsScalar A)
    (h_comm : Commute A B) :
    ∃ α β : ℝ, B = α • (1 : Matrix (Fin 2) (Fin 2) ℝ) + β • A := by
  have h_eq : A * B = B * A := h_comm
  have h00 := congr_fun (congr_fun h_eq 0) 0
  have h01 := congr_fun (congr_fun h_eq 0) 1
  have h10 := congr_fun (congr_fun h_eq 1) 0
  have h11 := congr_fun (congr_fun h_eq 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10 h11
  have eq1 : A 0 1 * B 1 0 = A 1 0 * B 0 1 := by linarith
  have eq2 : A 0 1 * (B 1 1 - B 0 0) = B 0 1 * (A 1 1 - A 0 0) := by linarith
  have eq3 : A 1 0 * (B 0 0 - B 1 1) = B 1 0 * (A 0 0 - A 1 1) := by linarith
  have h_cases : A 0 1 ≠ 0 ∨ A 1 0 ≠ 0 ∨ A 0 0 ≠ A 1 1 := by
    by_contra h_contra
    push_neg at h_contra
    obtain ⟨hb, hc, had⟩ := h_contra
    exact h_not_scalar ⟨A 0 0, by ext i j; fin_cases i <;> fin_cases j <;> simp [hb, hc, had]⟩
  rcases h_cases with hb | hc | had
  · refine ⟨B 0 0 - B 0 1 / A 0 1 * A 0 0, B 0 1 / A 0 1, ?_⟩
    have c01 : B 0 1 = B 0 1 / A 0 1 * A 0 1 := (div_mul_cancel₀ _ hb).symm
    have c10 : B 1 0 = B 0 1 / A 0 1 * A 1 0 := by
      have h := eq1; field_simp at h ⊢; linarith
    have c11 : B 1 1 = B 0 0 - B 0 1 / A 0 1 * A 0 0 + B 0 1 / A 0 1 * A 1 1 := by
      have h := eq2; field_simp at h ⊢; linarith
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.add_apply, Matrix.smul_apply] <;> linarith [c01, c10, c11]
  · refine ⟨B 0 0 - B 1 0 / A 1 0 * A 0 0, B 1 0 / A 1 0, ?_⟩
    have c01 : B 0 1 = B 1 0 / A 1 0 * A 0 1 := by
      have h := eq1; field_simp at h ⊢; linarith
    have c10 : B 1 0 = B 1 0 / A 1 0 * A 1 0 := (div_mul_cancel₀ _ hc).symm
    have c11 : B 1 1 = B 0 0 - B 1 0 / A 1 0 * A 0 0 + B 1 0 / A 1 0 * A 1 1 := by
      have h := eq3; field_simp at h ⊢; linarith
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.add_apply, Matrix.smul_apply] <;> linarith [c01, c10, c11]
  · have hne : A 1 1 - A 0 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm had)
    refine ⟨B 0 0 - (B 1 1 - B 0 0) / (A 1 1 - A 0 0) * A 0 0,
            (B 1 1 - B 0 0) / (A 1 1 - A 0 0), ?_⟩
    have c01 : B 0 1 = (B 1 1 - B 0 0) / (A 1 1 - A 0 0) * A 0 1 := by
      have h := eq2; field_simp at h ⊢; linarith
    have c10 : B 1 0 = (B 1 1 - B 0 0) / (A 1 1 - A 0 0) * A 1 0 := by
      have h := eq3; field_simp at h ⊢; linarith
    have c11 : B 1 1 = B 0 0 - (B 1 1 - B 0 0) / (A 1 1 - A 0 0) * A 0 0 +
        (B 1 1 - B 0 0) / (A 1 1 - A 0 0) * A 1 1 := by
      field_simp; ring
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.add_apply, Matrix.smul_apply] <;> linarith [c01, c10, c11]

lemma commute_trans_of_not_isScalar_2x2 (A B C : Matrix (Fin 2) (Fin 2) ℝ)
    (h_not_scalar : ¬ IsScalar A) (hAB : Commute A B) (hAC : Commute A C) : Commute B C := by
  obtain ⟨α₁, β₁, rfl⟩ := eq_linear_combination_of_commute_not_isScalar A B h_not_scalar hAB
  obtain ⟨α₂, β₂, rfl⟩ := eq_linear_combination_of_commute_not_isScalar A C h_not_scalar hAC
  change (α₁ • 1 + β₁ • A) * (α₂ • 1 + β₂ • A) = (α₂ • 1 + β₂ • A) * (α₁ • 1 + β₁ • A)
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply] <;> ring

lemma not_works_for_two : ¬∃ A : Fin 2025 → Matrix (Fin 2) (Fin 2) ℝ,
    ∀ i j, A i * A j = A j * A i ↔ cyclic_adjacent i j := by
  rintro ⟨A, hA⟩
  have h_comm_01 : Commute (A 0) (A 1) := (hA 0 1).mpr (by unfold cyclic_adjacent; decide)
  have h_comm_12 : Commute (A 1) (A 2) := (hA 1 2).mpr (by unfold cyclic_adjacent; decide)
  have h_comm_10 : Commute (A 1) (A 0) := h_comm_01.symm
  by_cases h_sc : IsScalar (A 1)
  · have h_comm_13 : Commute (A 1) (A 3) := commute_all_of_isScalar (A 1) h_sc (A 3)
    have : cyclic_adjacent 1 3 := (hA 1 3).mp h_comm_13
    revert this; unfold cyclic_adjacent; decide
  · have h_comm_02 : Commute (A 0) (A 2) :=
      commute_trans_of_not_isScalar_2x2 (A 1) (A 0) (A 2) h_sc h_comm_10 h_comm_12
    have : cyclic_adjacent 0 2 := (hA 0 2).mp h_comm_02
    revert this; unfold cyclic_adjacent; decide

theorem putnam_2025_a4 :
  IsLeast {k : ℕ | k > 0 ∧ ∃ A : Fin 2025 → Matrix (Fin k) (Fin k) ℝ,
    ∀ i j, A i * A j = A j * A i ↔ |(i : ℤ) - (j : ℤ)| ∈ ({0, 1, 2024} : Set ℤ)} 3 := by
  refine ⟨⟨by norm_num, A, construction_works⟩, fun k ⟨_, A_k, hA⟩ ↦ ?_⟩
  rcases k with _ | _ | _ | _
  · omega
  · exact (not_works_for_one ⟨A_k, hA⟩).elim
  · exact (not_works_for_two ⟨A_k, hA⟩).elim
  · omega
