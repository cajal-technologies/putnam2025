import Mathlib
set_option pp.numericTypes true
set_option pp.funBinderTypes true
set_option maxHeartbeats 0
open Finset ZMod Classical Polynomial
noncomputable def gPB5 (p : ℕ) [Fact p.Prime] : Equiv.Perm (ZMod p) where
  toFun k := -1 - k⁻¹
  invFun k := (-1 - k)⁻¹
  left_inv k := by simp [inv_inv]
  right_inv k := by simp [inv_inv]
private lemma b5_count (p : ℕ) [hp : Fact p.Prime] (_ : 3 < p)
    (σ : Equiv.Perm (ZMod p)) (hσ : ∀ k : ZMod p, σ k = -1 - k⁻¹) (S : Finset (ZMod p))
    (orb : ∀ k : ZMod p, k ≠ 0 → k ≠ -1 → σ k ≠ k → k ∈ S ∨ σ k ∈ S ∨ σ (σ k) ∈ S) :
    p - 4 ≤ 3 * S.card := by
  let f : ZMod p → ℕ := fun k => if k ∈ S then 1 else 0
  let g : ZMod p → ℕ := fun k => f k + f (σ k) + f (σ (σ k))
  have hfS : ∑ k : ZMod p, f k = S.card := by
    simp only [f, ← card_filter (· ∈ S) univ]; congr 1; ext k; simp
  have h3S : 3 * S.card = ∑ k : ZMod p, g k := by
    have h1 : ∑ k : ZMod p, f (σ k) = S.card := by rw [← hfS]; exact Equiv.Perm.sum_comp σ univ f (by simp)
    have h2 : ∑ k : ZMod p, f (σ (σ k)) = S.card := by rw [← hfS]; exact Equiv.Perm.sum_comp (σ*σ) univ f (by simp)
    simp [g, hfS, h1, h2, sum_add_distrib]; omega
  rw [h3S]
  have gbd : ∀ k : ZMod p, k ≠ 0 → k ≠ -1 → σ k ≠ k → 1 ≤ g k := by
    intro k h0 h1 hfx; simp only [g, f]
    rcases orb k h0 h1 hfx with h|h|h <;> simp [if_pos h] <;> omega
  have hfix (k : ZMod p) (h0 : k ≠ 0) (_ : k ≠ -1) (hfx : σ k = k) : k^2+k+1=0 := by
    have : -1-k⁻¹=k := by rw [← hσ]; exact hfx
    have : k*k⁻¹=k*(-1-k) := by rw [show k⁻¹=-1-k from by linear_combination -this]
    rw [mul_inv_cancel₀ h0] at this; linear_combination this
  let good := univ.filter (fun k : ZMod p => k ≠ 0 ∧ k ≠ -1 ∧ σ k ≠ k)
  suffices p-4 ≤ good.card from le_trans this (by
    calc good.card = ∑ _k ∈ good, 1 := by simp
      _ ≤ ∑ k ∈ good, g k := by
          apply sum_le_sum; intro k hk
          exact gbd k (mem_filter.mp hk).2.1 (mem_filter.mp hk).2.2.1 (mem_filter.mp hk).2.2.2
      _ ≤ ∑ k, g k := sum_le_univ_sum_of_nonneg (fun k => Nat.zero_le _))
  let bad := univ.filter (fun k : ZMod p => ¬(k ≠ 0 ∧ k ≠ -1 ∧ σ k ≠ k))
  rw [show good = badᶜ from by ext k; simp [good, bad], card_compl]
  suffices bad.card ≤ 4 by rw [Fintype.card, card_univ, ZMod.card p]; omega
  calc bad.card ≤ (({0,-1} : Finset (ZMod p)) ∪
      ({k : ZMod p | k^2+k+1=0} : Set _).toFinset).card := card_le_card (by
        intro k hk; simp only [bad, mem_filter, mem_univ, true_and, not_and, not_not] at hk
        simp only [mem_union, mem_insert, mem_singleton, Set.mem_toFinset, Set.mem_setOf]
        by_cases h0 : k = 0; · exact Or.inl (Or.inl h0)
        by_cases h1 : k = -1; · exact Or.inl (Or.inr h1)
        exact Or.inr (hfix k h0 h1 (hk h0 h1)))
    _ ≤ ({0,-1} : Finset (ZMod p)).card +
        ({k : ZMod p | k^2+k+1=0} : Set _).toFinset.card := card_union_le _ _
    _ ≤ 2 + 2 := by
        apply Nat.add_le_add
        · exact le_trans (card_insert_le _ _) (by simp [card_singleton])
        · have hnd : ((X:(ZMod p)[X])^2+X+1).natDegree = 2 := by compute_degree!
          have hne : ((X:(ZMod p)[X])^2+X+1) ≠ 0 := by intro h; rw [h] at hnd; simp at hnd
          calc ({k : ZMod p | k^2+k+1=0} : Set _).toFinset.card
              ≤ ((X:(ZMod p)[X])^2+X+1).roots.toFinset.card := card_le_card (by
                intro k; simp [mem_roots hne, eval_add, eval_pow, eval_X, eval_one])
            _ ≤ ((X:(ZMod p)[X])^2+X+1).roots.card := Multiset.toFinset_card_le _
            _ ≤ 2 := by have := card_roots hne; rw [degree_eq_natDegree hne, hnd] at this; exact_mod_cast this
    _ = 4 := by omega
private lemma b5_orb (p : ℕ) [hp : Fact p.Prime] (hp3 : 3 < p) :
    p-4 ≤ 3 * #{k : ZMod p | k ≠ 0 ∧ k ≠ -1 ∧ (k+1)⁻¹.val < k⁻¹.val} := by
  let S : Finset (ZMod p) := {k : ZMod p | k ≠ 0 ∧ k ≠ -1 ∧ (k+1)⁻¹.val < k⁻¹.val}
  let σ := gPB5 p; have hσ (k : ZMod p) : σ k = -1 - k⁻¹ := rfl
  have hvn1 : (-1 : ZMod p).val = p - 1 := by
    obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by omega⟩; exact ZMod.val_neg_one n
  have hva1 (a : ZMod p) (ha : a ≠ -1) : (a + 1).val = a.val + 1 := by
    have ha' : a.val ≠ p - 1 := by intro h; apply ha; exact ZMod.val_injective p (by rw [h, hvn1])
    have := ZMod.val_lt a
    rw [ZMod.val_add, ZMod.val_one p]; exact Nat.mod_eq_of_lt (by omega)
  have hs0 (k : ZMod p) (h1 : k ≠ -1) : σ k ≠ 0 := by
    rw [hσ]; intro h; apply h1; apply inv_injective; linear_combination -h
  have hs1z (k : ZMod p) (h0 : k ≠ 0) : σ k ≠ -1 := by
    rw [hσ]; intro h; apply h0; exact inv_injective (by linear_combination -h)
  have hin1 (x : ZMod p) (hx : x ≠ -1) : x⁻¹ ≠ -1 := by
    intro h; exact hx (by rw [← inv_inv x, h, inv_neg, inv_one])
  have hstep (k : ZMod p) (h0 : k ≠ 0) (h1 : k ≠ -1) :
      (-1 - k⁻¹ : ZMod p)⁻¹ = (k + 1)⁻¹ - 1 := by
    have hk1 : k + 1 ≠ 0 := by intro h; exact h1 (by linear_combination h)
    have st : (1 + k⁻¹) * (k + 1 : ZMod p)⁻¹ = k⁻¹ := by
      conv_lhs => rw [show (1 : ZMod p) + k⁻¹ = (k + 1) * k⁻¹ from by
        rw [add_mul, mul_inv_cancel₀ h0, one_mul]]
      rw [show (k+1)*k⁻¹*(k+1)⁻¹ = k⁻¹*((k+1)*(k+1)⁻¹) from by ring]
      rw [mul_inv_cancel₀ hk1, mul_one]
    exact inv_eq_of_mul_eq_one_right (by
      calc (-1 - k⁻¹) * ((k+1)⁻¹ - 1) = (1+k⁻¹)*(1-(k+1)⁻¹) := by ring
        _ = (1+k⁻¹) - (1+k⁻¹)*(k+1)⁻¹ := by ring
        _ = (1+k⁻¹) - k⁻¹ := by rw [st]
        _ = 1 := by ring)
  have hkey (k : ZMod p) (h0 : k ≠ 0) (h1 : k ≠ -1) : (k+1)⁻¹ = (σ k)⁻¹ + 1 := by
    rw [hσ, hstep k h0 h1]; ring
  have hσ3 (k : ZMod p) (h0 : k ≠ 0) (h1 : k ≠ -1) : σ (σ (σ k)) = k := by
    change gPB5 p (gPB5 p (gPB5 p k)) = k; simp only [gPB5, Equiv.coe_fn_mk]
    rw [hstep k h0 h1, show (-1:ZMod p)-((k+1)⁻¹-1)= -(k+1)⁻¹ from by ring,
        inv_neg, inv_inv, show (-1:ZMod p) - (-(k + 1))=k from by ring]
  have orb (k : ZMod p) (h0 : k ≠ 0) (h1 : k ≠ -1) (hf : σ k ≠ k) :
      k ∈ S ∨ σ k ∈ S ∨ σ (σ k) ∈ S := by
    by_contra hall; push_neg at hall; obtain ⟨a, b, c⟩ := hall
    have g0 := hs0 k h1; have g1 := hs1z k h0
    have gg0 := hs0 (σ k) g1; have gg1 := hs1z (σ k) g0
    have gg (x : ZMod p) (x0 : x ≠ 0) (x1 : x ≠ -1) (xS : x ∉ S) :
        (σ x)⁻¹.val ≥ x⁻¹.val := by
      simp only [S, mem_filter, mem_univ, true_and, not_and, not_lt] at xS
      have hge := xS x0 x1
      rw [hkey x x0 x1, hva1 _ (hin1 (σ x) (hs1z x x0))] at hge
      have : (x+1)⁻¹ ≠ x⁻¹ := fun h => one_ne_zero (by linear_combination inv_injective h)
      have : (x+1)⁻¹.val ≠ x⁻¹.val := fun h => this ((ZMod.val_injective p) h)
      rw [hkey x x0 x1, hva1 _ (hin1 (σ x) (hs1z x x0))] at this; omega
    have v1 := gg k h0 h1 a; have v2 := gg (σ k) g0 g1 b
    have v3 := gg (σ (σ k)) gg0 gg1 c; rw [hσ3 k h0 h1] at v3
    exact hf (inv_inj.mp ((ZMod.val_injective p) (by omega)))
  exact b5_count p hp3 σ hσ S orb
theorem putnam_2025_b5 (p : ℕ) [hp : Fact p.Prime] (hp3 : 3 < p) :
  (#{k : ZMod p | k ≠ 0 ∧ k ≠ -1 ∧ (k + 1)⁻¹.val < k⁻¹.val} : ℝ) > p / 4 - 1 := by
  have hp5 : 5 ≤ p := by
    by_contra h; push_neg at h; interval_cases p; exact absurd hp.out (by decide)
  have h4 : 4 ≤ p := by omega
  have hsuff := b5_orb p hp3
  set Sc := #{k : ZMod p | k ≠ 0 ∧ k ≠ -1 ∧ (k+1)⁻¹.val < k⁻¹.val}
  have : (p : ℝ) - 4 ≤ 3 * (Sc : ℝ) := by
    have := @Nat.cast_le ℝ _ _ _ |>.mpr hsuff
    rwa [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub h4] at this
  linarith [show (p : ℝ) ≥ 5 from by exact_mod_cast hp5]
