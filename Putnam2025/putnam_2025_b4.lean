import Mathlib

set_option linter.unusedVariables false

-- =============================================================================
-- Definitions
-- =============================================================================

def MatrixProp (n : ℕ) (A : ℕ → ℕ → ℕ) : Prop :=
  (∀ i j : ℕ, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n → i + j ≤ n → A i j = 0) ∧
  (∀ i j : ℕ, 1 ≤ i → i ≤ n - 1 → 1 ≤ j → j ≤ n →
    A (i + 1) j = A i j ∨ A (i + 1) j = A i j + 1) ∧
  (∀ i j : ℕ, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n - 1 →
    A i (j + 1) = A i j ∨ A i (j + 1) = A i j + 1)

def colSum (n : ℕ) (A : ℕ → ℕ → ℕ) (j : ℕ) : ℕ :=
  Finset.sum (Finset.range n) (fun i => A (i + 1) j)

def colNonzeros (n : ℕ) (A : ℕ → ℕ → ℕ) (j : ℕ) : ℕ :=
  ((Finset.range n).filter (fun i => A (i + 1) j ≠ 0)).card

def totalSum (n : ℕ) (A : ℕ → ℕ → ℕ) : ℕ :=
  Finset.sum (Finset.range n) (fun j => colSum n A (j + 1))

def nonzeroCount (n : ℕ) (A : ℕ → ℕ → ℕ) : ℕ :=
  Finset.sum (Finset.range n) (fun j => colNonzeros n A (j + 1))

open Finset BigOperators

-- =============================================================================
-- PART A: Core arithmetic step
-- =============================================================================

lemma core_step_ineq (n c S T : ℕ)
    (h_vert : 2 * S ≤ c * (c + 1))
    (h_horiz : S ≤ T + c)
    (h_bound : c ≤ n) :
    3 * S ≤ (n + 2) * c + T := by
  zify at *
  nlinarith [sq_nonneg (c : ℤ), sq_nonneg ((c : ℤ) - (n : ℤ)), sq_nonneg ((c : ℤ) - (T : ℤ))]

-- =============================================================================
-- PART B: Abstract inequality by induction
-- =============================================================================

lemma abstract_ineq_strong
    (k : ℕ)
    (c S : ℕ → ℕ)
    (h_vert : ∀ j, j < k → 2 * S j ≤ c j * (c j + 1))
    (h_horiz : ∀ j, j < k → S j ≤ (∑ m ∈ range (j + 1), c m))
    (h_bound : ∀ j, j < k → c j ≤ j + 1) :
    3 * (∑ j ∈ range k, S j) ≤ (k + 2) * (∑ j ∈ range k, c j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, sum_range_succ]
    have := ih (fun j hj => h_vert j (by omega)) (fun j hj => h_horiz j (by omega)) (fun j hj => h_bound j (by omega))
    have := core_step_ineq (k + 1) (c k) (S k) (∑ j ∈ range k, c j)
      (h_vert k (by omega)) (by have := h_horiz k (by omega); rwa [sum_range_succ] at this) (h_bound k (by omega))
    nlinarith

-- =============================================================================
-- PART C: Gauss bound helpers
-- =============================================================================

private lemma val_le_count (f : ℕ → ℕ) (h0 : f 0 = 0)
    (hstep : ∀ i, f (i + 1) = f i ∨ f (i + 1) = f i + 1)
    (k : ℕ) : f (k + 1) ≤ ((range (k + 1)).filter (fun i => f (i + 1) ≠ 0)).card := by
  induction k with
  | zero =>
    rw [range_add_one, filter_insert]
    have := hstep 0; rw [h0] at this
    rcases this with h | h <;> simp [h]
  | succ k ih =>
    rw [show k + 1 + 1 = (k + 1) + 1 from rfl, range_add_one, filter_insert]
    split_ifs with h_nz
    · rw [card_insert_of_notMem (by simp)]
      have := hstep (k + 1)
      omega
    · push_neg at h_nz; rw [h_nz]; exact Nat.zero_le _

private lemma sum_bound (f : ℕ → ℕ) (h0 : f 0 = 0)
    (hstep : ∀ i, f (i + 1) = f i ∨ f (i + 1) = f i + 1)
    (m : ℕ) :
    2 * ∑ i ∈ range m, f (i + 1) ≤
      ((range m).filter (fun i => f (i + 1) ≠ 0)).card *
      (((range m).filter (fun i => f (i + 1) ≠ 0)).card + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, range_add_one, filter_insert]
    by_cases hfm : f (m + 1) ≠ 0
    · rw [if_pos hfm, card_insert_of_notMem (by simp)]
      have hb := val_le_count f h0 hstep m
      rw [range_add_one, filter_insert, if_pos hfm, card_insert_of_notMem (by simp)] at hb
      set c := ((range m).filter (fun i => f (i + 1) ≠ 0)).card
      change _ ≤ c * (c + 1) at ih
      change f (m + 1) ≤ c + 1 at hb
      nlinarith
    · rw [if_neg hfm]
      push_neg at hfm; rw [hfm, Nat.add_zero]; exact ih

-- =============================================================================
-- PART D: colSum_vertical_bound
-- =============================================================================

lemma colSum_vertical_bound (n : ℕ) (A : ℕ → ℕ → ℕ) (h : MatrixProp n A)
    (hn : 2 ≤ n) (j : ℕ) (hj : j < n) :
    2 * colSum n A (j + 1) ≤ colNonzeros n A (j + 1) * (colNonzeros n A (j + 1) + 1) := by
  have hj1 : 1 ≤ j + 1 := by omega
  have hj1' : j + 1 ≤ n := by omega
  have A1j_le_1 : A 1 (j + 1) ≤ 1 := by
    by_cases hle : 1 + (j + 1) ≤ n
    · have := h.1 1 (j + 1) (by omega) (by omega) hj1 hj1' hle; omega
    · have h_prev : A 1 j = 0 := by apply h.1 1 j (by omega) (by omega) (by omega) (by omega); omega
      have h_grow := h.2.2 1 j (by omega) (by omega) (by omega) (by omega)
      omega
  let f : ℕ → ℕ := fun i => match i with
    | 0 => 0
    | i + 1 => if i + 1 ≤ n then A (i + 1) (j + 1) else A n (j + 1)
  have f0 : f 0 = 0 := rfl
  have f_eq : ∀ i, i < n → f (i + 1) = A (i + 1) (j + 1) := fun i _ => if_pos (by omega)
  have fstep : ∀ i, f (i + 1) = f i ∨ f (i + 1) = f i + 1 := by
    intro i
    match i with
    | 0 => dsimp [f]; rw [if_pos (by omega)]; omega
    | i + 1 =>
      dsimp [f]
      by_cases hi : i + 2 ≤ n
      · rw [if_pos hi, if_pos (by omega)]
        exact h.2.1 (i + 1) (j + 1) (by omega) (by omega) hj1 hj1'
      · by_cases hi' : i + 1 ≤ n
        · rw [if_neg hi, if_pos hi']
          have h_eq : A (i + 1) (j + 1) = A n (j + 1) := by congr 1; omega
          rw [h_eq]; left; rfl
        · rw [if_neg hi, if_neg hi']; left; rfl
  have hcs : colSum n A (j + 1) = ∑ i ∈ range n, f (i + 1) := by
    unfold colSum; apply sum_congr rfl; intro i hi; rw [f_eq i (mem_range.mp hi)]
  have hcn : colNonzeros n A (j + 1) = ((range n).filter (fun i => f (i + 1) ≠ 0)).card := by
    unfold colNonzeros; congr 1; ext i; simp only [mem_filter, mem_range]
    constructor <;> intro ⟨hi, hne⟩ <;> exact ⟨hi, by rwa [f_eq i hi] at *⟩
  rw [hcs, hcn]
  exact sum_bound f f0 fstep n

-- =============================================================================
-- PART E: colNonzeros_le_index
-- =============================================================================

lemma colNonzeros_le_index (n : ℕ) (A : ℕ → ℕ → ℕ) (h : MatrixProp n A)
    (j : ℕ) (hj : j < n) :
    colNonzeros n A (j + 1) ≤ j + 1 := by
  unfold colNonzeros
  calc ((range n).filter (fun i => A (i + 1) (j + 1) ≠ 0)).card
      ≤ ((range n).filter (fun i => (i + 1) + (j + 1) > n)).card := by
        apply card_le_card; intro i hi
        simp only [mem_filter, mem_range] at hi ⊢
        exact ⟨hi.1, by by_contra hle; push_neg at hle
                        exact hi.2 (h.1 (i+1) (j+1) (by omega) (by omega) (by omega) (by omega) hle)⟩
    _ = j + 1 := by
        have : filter (fun i => i + 1 + (j + 1) > n) (range n) = Ico (n - (j + 1)) n := by
          ext i; simp only [mem_filter, mem_range, mem_Ico]; omega
        rw [this, Nat.card_Ico]; omega

-- =============================================================================
-- PART F: colSum_horizontal_step
-- =============================================================================

lemma colSum_horizontal_step (n : ℕ) (A : ℕ → ℕ → ℕ)
    (h : MatrixProp n A) (hn : 2 ≤ n) (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ n - 1) :
    colSum n A (j + 1) ≤ colSum n A j + colNonzeros n A (j + 1) := by
  unfold colSum colNonzeros
  have hterm : ∀ i ∈ range n, A (i+1) (j+1) ≤ A (i+1) j + (if A (i+1) (j+1) ≠ 0 then 1 else 0) := by
    intro i hi; simp only [mem_range] at hi
    have := h.2.2 (i+1) j (by omega) (by omega) hj hj'
    split_ifs <;> omega
  calc ∑ i ∈ range n, A (i+1) (j+1)
      ≤ ∑ i ∈ range n, (A (i+1) j + if A (i+1) (j+1) ≠ 0 then 1 else 0) := sum_le_sum hterm
    _ = ∑ i ∈ range n, A (i+1) j + ∑ i ∈ range n, (if A (i+1) (j+1) ≠ 0 then 1 else 0) := sum_add_distrib
    _ = ∑ i ∈ range n, A (i+1) j + ((range n).filter (fun i => A (i+1) (j+1) ≠ 0)).card := by
        congr 1; rw [card_filter]

-- =============================================================================
-- PART G: col1_entry_le_one
-- =============================================================================

lemma col1_entry_le_one (n : ℕ) (hn : 2 ≤ n) (A : ℕ → ℕ → ℕ)
    (h : MatrixProp n A) (i : ℕ) (hi : i < n) : A (i + 1) 1 ≤ 1 := by
  by_cases hi_small : i + 2 ≤ n
  · have := h.1 (i+1) 1 (by omega) (by omega) (by omega) (by omega) hi_small; omega
  · have hprev : A i 1 = 0 := by
      by_cases hi_eq : i = 0 <;> [omega; exact h.1 i 1 (by omega) (by omega) (by omega) (by omega) (by omega)]
    have hgr := h.2.1 i 1 (by omega) (by omega) (by omega) (by omega)
    omega

-- =============================================================================
-- PART H: colSum_telescoped_bound
-- =============================================================================

lemma colSum_telescoped_bound (n : ℕ) (A : ℕ → ℕ → ℕ)
    (h : MatrixProp n A) (hn : 2 ≤ n) (k : ℕ) (hk : k < n) :
    colSum n A (k + 1) ≤
      ∑ m ∈ range (k + 1), colNonzeros n A (m + 1) := by
  induction k with
  | zero =>
    rw [sum_range_one]
    unfold colSum colNonzeros
    calc ∑ i ∈ range n, A (i+1) 1
        = ∑ i ∈ (range n).filter (fun i => A (i+1) 1 ≠ 0), A (i+1) 1 := by rw [← sum_filter_ne_zero]
      _ ≤ ∑ i ∈ (range n).filter (fun i => A (i+1) 1 ≠ 0), 1 := by
          refine sum_le_sum fun i hi => col1_entry_le_one n hn A h i (mem_range.mp (mem_filter.mp hi).1)
      _ = ((range n).filter (fun i => A (i+1) 1 ≠ 0)).card := by rw [sum_const, Nat.smul_one_eq_cast, Nat.cast_id]
  | succ k ih =>
    rw [sum_range_succ]
    have := colSum_horizontal_step n A h hn (k+1) (by omega) (by omega)
    linarith [ih (by omega)]

-- =============================================================================
-- Main Theorem
-- =============================================================================

theorem putnam_2025_b4 (n : ℕ) (hn : 2 ≤ n) (A : ℕ → ℕ → ℕ) (h : MatrixProp n A) :
    3 * totalSum n A ≤ (n + 2) * nonzeroCount n A := by
  unfold totalSum nonzeroCount
  exact abstract_ineq_strong n (fun j => colNonzeros n A (j + 1)) (fun j => colSum n A (j + 1))
    (fun j hj => colSum_vertical_bound n A h hn j hj)
    (fun j hj => colSum_telescoped_bound n A h hn j hj)
    (fun j hj => colNonzeros_le_index n A h j hj)
