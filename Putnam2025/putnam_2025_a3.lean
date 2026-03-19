import Mathlib
set_option maxHeartbeats 0
open Classical Finset

abbrev State (n : ℕ) : Type := (Fin n → Fin 3) × Finset (Fin n → Fin 3)

abbrev State.validNext {n : ℕ} (s : State n) : Finset (State n) :=
  {s' |
    s'.1 ∈ s.2 ∧
    (∃ (i : Fin n) (δ : ({1, -1} : Finset ℤ)),
      s'.1 i = s.1 i + δ.val ∧ ∀ j ≠ i, s'.1 j = s.1 j) ∧
    s'.2 = s.2.erase s'.1}

abbrev State.init (n : ℕ) : State n :=
  ⟨fun _ ↦ 0, Finset.univ.erase (fun _ ↦ 0)⟩

abbrev Strategy (n : ℕ) : Type := State n → State n

abbrev IsRollout {n : ℕ} (a b : Strategy n) (s : ℕ → State n) : Prop :=
  s 0 = State.init n ∧
  (∀ i, Even i → s (i + 1) = a (s i)) ∧
  (∀ i, Odd i → s (i + 1) = b (s i))

def firstNonZero {n : ℕ} (config : Fin n → Fin 3) : Option (Fin n) :=
  (Finset.univ.filter (fun i => config i ≠ 0)).min

def mu {n : ℕ} (config : Fin n → Fin 3) : Fin n → Fin 3 :=
  fun i =>
    match firstNonZero config with
    | none => config i
    | some k =>
        if i = k then
          if config k = 1 then 2 else 1
        else
          config i

def adjacent {n : ℕ} (c1 c2 : Fin n → Fin 3) : Prop :=
  ∃ (i : Fin n),
    ((c1 i).val + 1 = (c2 i).val ∨ (c2 i).val + 1 = (c1 i).val) ∧
    ∀ j, j ≠ i → c1 j = c2 j

lemma firstNonZero_mu_stable {n : ℕ} (config : Fin n → Fin 3) (k : Fin n)
    (hk : firstNonZero config = some k) :
    firstNonZero (mu config) = some k := by
  have hk_ne : config k ≠ 0 := by simpa using Finset.mem_of_min hk
  unfold firstNonZero mu
  rw [hk]
  have h_eq : (Finset.univ.filter (fun i =>
      (if i = k then (if config k = 1 then 2 else 1) else config i) ≠ 0)) =
         (Finset.univ.filter (fun i => config i ≠ 0)) := by
    ext j; simp; by_cases h : j = k <;> simp [h, hk_ne]; split_ifs <;> decide
  rw [h_eq]
  exact hk

lemma mu_involution {n : ℕ} (config : Fin n → Fin 3) (h : config ≠ fun _ => 0) :
  mu (mu config) = config := by
  generalize hk : firstNonZero config = k_opt
  cases k_opt with
  | none =>
    exfalso; apply h; ext i
    have hc : config i = 0 := by
      by_contra h_neq
      have h_in : i ∈ Finset.univ.filter (fun x => config x ≠ 0) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact h_neq
      have ⟨j, hj⟩ := Finset.min_of_nonempty ⟨i, h_in⟩
      unfold firstNonZero at hk
      rw [hj] at hk
      contradiction
    exact congrArg (·.val) hc
  | some k =>
    have hk_ne : config k ≠ 0 := by simpa using Finset.mem_of_min hk
    have hk_mu : firstNonZero (mu config) = some k := firstNonZero_mu_stable config k hk
    ext i
    have h_mu_config : mu config = fun j => if j = k then (if config k = 1 then 2 else 1) else config j := by
      ext j; unfold mu; rw [hk]
    suffices mu (mu config) i = config i by exact congrArg (·.val) this
    unfold mu
    change (match firstNonZero (mu config) with | none => (mu config) i | some k' => if i = k' then if (mu config) k' = 1 then 2 else 1 else (mu config) i) = config i
    rw [hk_mu, h_mu_config]
    by_cases h_eq : i = k
    · subst i
      by_cases h1 : config k = 1
      · simp_all
      · have h2 : config k = 2 := by
          apply Fin.eq_of_val_eq
          have : (config k).val < 3 := (config k).2
          have : (config k).val ≠ 0 := fun h0 => hk_ne (Fin.eq_of_val_eq h0)
          have : (config k).val ≠ 1 := fun h_val1 => h1 (Fin.eq_of_val_eq h_val1)
          omega
        simp_all
    · simp [h_eq]

lemma mu_adjacent {n : ℕ} (config : Fin n → Fin 3) (h : config ≠ fun _ => 0) :
  adjacent config (mu config) := by
  generalize hk : firstNonZero config = k_opt
  cases k_opt with
  | none =>
    exfalso; apply h; ext i
    have hc : config i = 0 := by
      by_contra h_neq
      have h_in : i ∈ Finset.univ.filter (fun x => config x ≠ 0) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact h_neq
      have ⟨j, hj⟩ := Finset.min_of_nonempty ⟨i, h_in⟩
      unfold firstNonZero at hk
      rw [hj] at hk
      contradiction
    exact congrArg (·.val) hc
  | some k =>
    have hk_ne_zero : config k ≠ 0 := by simpa using Finset.mem_of_min hk
    use k
    constructor
    · unfold mu; rw [hk]; dsimp
      by_cases h1 : config k = 1
      · left; simp_all
      · right
        have h2 : config k = 2 := by
          have : (config k).val < 3 := (config k).2
          have : (config k).val ≠ 0 := fun h0 => hk_ne_zero (Fin.eq_of_val_eq h0)
          have : (config k).val ≠ 1 := fun h_val1 => h1 (Fin.eq_of_val_eq h_val1)
          omega
        simp_all
    · intro j hj; unfold mu; rw [hk]; simp [hj]

lemma mu_ne_zero {n : ℕ} (config : Fin n → Fin 3) (h : config ≠ fun _ => 0) :
  mu config ≠ fun _ => 0 := by
  unfold mu; split
  · exact h
  · rename_i k _; rw [Function.ne_iff]; use k
    simp only [ite_true]; split <;> decide

lemma mu_injective {n : ℕ} (c1 c2 : Fin n → Fin 3)
    (h1 : c1 ≠ fun _ => 0) (h2 : c2 ≠ fun _ => 0) (h : mu c1 = mu c2) :
  c1 = c2 := by
  have := congr_arg mu h
  rw [mu_involution c1 h1, mu_involution c2 h2] at this
  exact this

def config_parity {n : ℕ} (config : Fin n → Fin 3) : ℕ :=
  (Finset.univ.sum fun i => (config i).val) % 2

lemma adjacent_flips_parity {n : ℕ} (c1 c2 : Fin n → Fin 3) (h : adjacent c1 c2) :
  config_parity c1 ≠ config_parity c2 := by
  rcases h with ⟨i, h_diff, h_eq⟩
  unfold config_parity
  have h_mem : i ∈ Finset.univ := Finset.mem_univ i
  rw [Finset.sum_eq_add_sum_diff_singleton h_mem]
  rw [Finset.sum_eq_add_sum_diff_singleton h_mem]
  have h_sum_rest : (Finset.univ \ {i}).sum (fun x => (c1 x).val) =
                     (Finset.univ \ {i}).sum (fun x => (c2 x).val) := by
    apply Finset.sum_congr rfl
    intro x hx
    simp only [Finset.mem_sdiff, Finset.mem_singleton] at hx
    exact congr_arg Fin.val (h_eq x hx.2)
  rw [h_sum_rest]
  omega

lemma config_parity_zero {n : ℕ} : config_parity (fun (_ : Fin n) => (0 : Fin 3)) = 0 := by
  unfold config_parity
  simp

lemma validNext_adjacent {n : ℕ} (s s' : State n) (h : s' ∈ s.validNext) :
    adjacent s.1 s'.1 := by
  simp only [State.validNext, Finset.mem_filter, Finset.mem_univ, true_and] at h
  rcases h with ⟨_, ⟨i, δ, h_eq, h_ne⟩, _⟩
  use i; constructor
  · have h_delta : δ.val = 1 ∨ δ.val = -1 := by
      have := δ.property
      simp only [Finset.mem_insert, Finset.mem_singleton] at this; exact this
    rcases h_delta with (h1 | h1) <;> omega
  · intro j hj; exact (h_ne j hj).symm

lemma parity_invariant {n : ℕ} (a b : Strategy n) (s : ℕ → State n)
    (h_rollout : IsRollout a b s) (k : ℕ)
    (h_valid : ∀ i < k, s (i + 1) ∈ (s i).validNext) :
    config_parity (s k).1 = k % 2 := by
  induction k with
  | zero =>
    have h0 : s 0 = State.init n := h_rollout.1
    have : (s 0).1 = fun _ => 0 := by rw [h0]
    rw [this, config_parity_zero]
  | succ m ih =>
    have h_step := h_valid m (Nat.lt_succ_self m)
    have h_adj := validNext_adjacent (s m) (s (m + 1)) h_step
    have h_flip := adjacent_flips_parity (s m).1 (s (m + 1)).1 h_adj
    have ihm := ih (fun i hi => h_valid i (by omega))
    rw [ihm] at h_flip
    have hp : config_parity (s (m + 1)).1 < 2 := Nat.mod_lt _ (by decide : 0 < 2)
    omega

lemma configs_distinct {n : ℕ} (a b : Strategy n) (s : ℕ → State n)
    (h_rollout : IsRollout a b s) (k : ℕ)
    (h_valid : ∀ i < k, s (i + 1) ∈ (s i).validNext) :
    ∀ i j, i < j → j ≤ k → (s i).1 ≠ (s j).1 := by
  have h_invariant : ∀ z ≤ k, ∀ m ≤ z, (s m).1 ∉ (s z).2 := by
    intro z hz
    induction z with
    | zero =>
      intro m hm
      have hm0 : m = 0 := Nat.le_zero.mp hm
      subst hm0
      rw [h_rollout.1]
      exact Finset.notMem_erase _ _
    | succ z ih =>
      intro m hm
      have h_step := h_valid z (by omega : z < k)
      simp only [State.validNext, Finset.mem_filter, Finset.mem_univ, true_and] at h_step
      have h_erase : (s (z + 1)).2 = (s z).2.erase (s (z + 1)).1 := h_step.2.2
      rw [h_erase]
      by_cases h_eq : m = z + 1
      · subst h_eq; exact Finset.notMem_erase _ _
      · have h_m_le_z : m ≤ z := by omega
        have h_not_old := ih (by omega : z ≤ k) m h_m_le_z
        intro h_in
        exact h_not_old (Finset.mem_of_mem_erase h_in)
  intro i j h_lt h_le
  match j, h_lt, h_le with
  | j + 1, h_lt, h_le =>
    have h_step := h_valid j (by omega : j < k)
    simp only [State.validNext, Finset.mem_filter, Finset.mem_univ, true_and] at h_step
    have h_in : (s (j + 1)).1 ∈ (s j).2 := h_step.1
    have h_not : (s i).1 ∉ (s j).2 := h_invariant j (by omega) i (by omega)
    intro h_eq
    rw [h_eq] at h_not
    exact h_not h_in

lemma validNext_mem_avail {n : ℕ} (s s' : State n) (h : s' ∈ s.validNext) :
    s'.1 ∈ s.2 := by
  simp only [State.validNext, Finset.mem_filter, Finset.mem_univ, true_and] at h
  exact h.1

lemma validNext_erase {n : ℕ} (s s' : State n) (h : s' ∈ s.validNext) :
    s'.2 = s.2.erase s'.1 := by
  simp only [State.validNext, Finset.mem_filter, Finset.mem_univ, true_and] at h
  exact h.2.2

lemma avail_characterization {n : ℕ} (a b : Strategy n) (s : ℕ → State n)
    (h_rollout : IsRollout a b s) (k : ℕ)
    (h_valid : ∀ i < k, s (i + 1) ∈ (s i).validNext) :
    (s k).2 = (Finset.univ.erase (fun (_ : Fin n) => (0 : Fin 3))) \
      (Finset.image (fun i => (s (i + 1)).1) (Finset.range k)) := by
  induction k with
  | zero =>
    simp only [Finset.range_zero, Finset.image_empty, Finset.sdiff_empty]
    have h0 := h_rollout.1
    rw [h0]
  | succ m ih =>
    have h_step := h_valid m (Nat.lt_succ_self m)
    have h_erase := validNext_erase _ _ h_step
    have ih' := ih (fun i hi => h_valid i (by omega))
    rw [h_erase, ih']
    rw [Finset.range_add_one, Finset.image_insert]
    ext x
    simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_image,
      Finset.mem_range, Finset.mem_univ, and_true]
    constructor
    · intro ⟨hne, hinit, hnot⟩
      exact ⟨hinit, fun h => h.elim (fun h => hne h) hnot⟩
    · intro ⟨hinit, hnot⟩
      refine ⟨fun h => hnot (Or.inl h), hinit, fun h => hnot (Or.inr h)⟩

lemma config_ne_zero_of_odd {n : ℕ} (a b : Strategy n) (s : ℕ → State n)
    (h_rollout : IsRollout a b s) (k : ℕ) (h_odd : Odd k)
    (h_valid : ∀ i < k, s (i + 1) ∈ (s i).validNext) :
    (s k).1 ≠ fun _ => 0 := by
  intro h_eq
  have h_par := parity_invariant a b s h_rollout k h_valid
  rw [h_eq, config_parity_zero] at h_par
  obtain ⟨m, hm⟩ := h_odd
  omega

lemma mu_flips_parity {n : ℕ} (config : Fin n → Fin 3) (h : config ≠ fun _ => 0) :
    config_parity (mu config) ≠ config_parity config := by
  have h_adj := mu_adjacent config h
  exact (adjacent_flips_parity config (mu config) h_adj).symm

lemma bob_plays_mu {n : ℕ} (a : Strategy n) (s : ℕ → State n)
    (h_rollout : IsRollout a (fun state => ⟨mu state.1, state.2.erase (mu state.1)⟩) s)
    (j : ℕ) (h_odd_j : Odd j) :
    (s (j + 1)).1 = mu (s j).1 := by
  have h_bob := h_rollout.2.2 j h_odd_j
  rw [h_bob]

lemma mu_response_available {n : ℕ} (a : Strategy n) (s : ℕ → State n)
    (h_rollout : IsRollout a (fun state => ⟨mu state.1, state.2.erase (mu state.1)⟩) s)
    (k : ℕ) (h_odd : Odd k)
    (h_before : ∀ i < k, s (i + 1) ∈ (s i).validNext) :
    mu (s k).1 ∈ (s k).2 := by
  let bob : Strategy n := fun state => ⟨mu state.1, state.2.erase (mu state.1)⟩
  have h_avail := avail_characterization a bob s h_rollout k h_before
  rw [h_avail]
  rw [Finset.mem_sdiff]
  have h_sk_ne : (s k).1 ≠ fun _ => 0 :=
    config_ne_zero_of_odd a bob s h_rollout k h_odd h_before
  constructor
  · rw [Finset.mem_erase]
    exact ⟨mu_ne_zero _ h_sk_ne, Finset.mem_univ _⟩
  · rw [Finset.mem_image]
    push_neg
    intro j hj
    rw [Finset.mem_range] at hj
    by_cases h_j1_odd : Odd (j + 1)
    · intro h_eq
      have h_par_sk := parity_invariant a bob s h_rollout k h_before
      have h_par_sj := parity_invariant a bob s h_rollout (j + 1)
        (fun i hi => h_before i (by omega))
      have h_mu_flip := mu_flips_parity (s k).1 h_sk_ne
      rw [← h_eq] at h_mu_flip
      rw [h_par_sj, h_par_sk] at h_mu_flip
      obtain ⟨m1, hm1⟩ := h_odd
      obtain ⟨m2, hm2⟩ := h_j1_odd
      omega
    · rw [Nat.not_odd_iff_even] at h_j1_odd
      have h_j_odd : Odd j := by simpa [Nat.even_add] using h_j1_odd
      have h_bob_play := bob_plays_mu a s h_rollout j h_j_odd
      intro h_eq
      rw [h_bob_play] at h_eq
      have h_sj_ne : (s j).1 ≠ fun _ => 0 :=
        config_ne_zero_of_odd a bob s h_rollout j h_j_odd
          (fun i hi => h_before i (by omega))
      have h_eq_configs := mu_injective (s j).1 (s k).1 h_sj_ne h_sk_ne h_eq
      have h_distinct := configs_distinct a bob s h_rollout k h_before j k
        (by omega) (le_refl k)
      exact h_distinct h_eq_configs

theorem putnam_2025_a3 (n : ℕ) (_hn : 1 ≤ n) :
  ∃ b : Strategy n, ∀ a : Strategy n,
    ∀ s : ℕ → State n, IsRollout a b s →
      ∃ k : ℕ, Even k ∧
        (∀ i < k, s (i + 1) ∈ (s i).validNext) ∧
        s (k + 1) ∉ (s k).validNext := by
  use fun state => ⟨mu state.1, state.2.erase (mu state.1)⟩
  intro a s h_rollout
  have h_terminates : ∃ k, s (k + 1) ∉ (s k).validNext := by
    by_contra h_never; push_neg at h_never
    let measure (k : ℕ) : ℕ := ((s k).2).card
    have h_decreasing : ∀ k, measure (k + 1) < measure k := by
      intro k; unfold measure
      have h_valid := h_never k
      simp only [State.validNext, Finset.mem_filter,
        Finset.mem_univ, true_and] at h_valid
      rcases h_valid with ⟨h_in, _, h_erase⟩
      rw [h_erase]; exact Finset.card_lt_card (Finset.erase_ssubset h_in)
    have : ∀ m, measure m + m ≤ measure 0 := by
      intro m; induction m with
      | zero => simp
      | succ m ihm =>
        have h_dec := h_decreasing m
        calc measure (m + 1) + (m + 1)
            ≤ (measure m - 1) + (m + 1) := by omega
          _ = measure m + m := by omega
          _ ≤ measure 0 := ihm
    specialize this (measure 0 + 1)
    have : measure (measure 0 + 1) ≥ 1 := by
      have : ((s (measure 0 + 1)).2).card ≥ 0 := Nat.zero_le _
      omega
    omega
  let k := Nat.find h_terminates
  use k
  constructor
  · by_contra h_not_even; rw [Nat.not_even_iff_odd] at h_not_even
    have h_fail : s (k + 1) ∉ (s k).validNext := Nat.find_spec h_terminates
    have h_before : ∀ i < k, s (i + 1) ∈ (s i).validNext := by
      intro i hi; by_contra hnot; exact Nat.find_min h_terminates hi hnot
    have h_bob : s (k + 1) = ⟨mu (s k).1, (s k).2.erase (mu (s k).1)⟩ :=
      h_rollout.2.2 k h_not_even
    rw [h_bob] at h_fail
    have h_valid : ⟨mu (s k).1, (s k).2.erase (mu (s k).1)⟩ ∈ (s k).validNext := by
      simp only [State.validNext, Finset.mem_filter,
        Finset.mem_univ, true_and]
      refine ⟨?_, ?_, trivial⟩
      · exact mu_response_available a s h_rollout k h_not_even h_before
      · have h_sk_ne_zero : (s k).1 ≠ fun _ => 0 := by
          intro h_eq
          have h_parity := parity_invariant a _ s h_rollout k h_before
          rw [h_eq, config_parity_zero] at h_parity
          obtain ⟨k', hk'⟩ := h_not_even
          omega
        have h_adj := mu_adjacent (s k).1 h_sk_ne_zero
        rcases h_adj with ⟨i, h_diff, h_same⟩
        use i
        rcases h_diff with (h_plus | h_minus)
        · use ⟨1, by decide⟩
          constructor
          · dsimp; omega
          · intro j hj; exact (h_same j hj).symm
        · use ⟨-1, by decide⟩
          constructor
          · dsimp; omega
          · intro j hj; exact (h_same j hj).symm
    contradiction
  constructor
  · intro i hi; by_contra hnot; exact Nat.find_min h_terminates hi hnot
  · exact Nat.find_spec h_terminates