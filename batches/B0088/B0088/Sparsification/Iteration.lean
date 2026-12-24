module

public import B0088.Sparsification.Step

@[expose] public section

namespace B0088

open Finset

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

theorem sum_finset_eq_sum_equivFin {α : Type*} (T : Finset α) (f : α → ℝ) :
    ∑ i ∈ T, f i = ∑ j : Fin T.card, f (T.equivFin.symm j) :=
  (sum_coe_sort T f).symm.trans (Equiv.sum_comp T.equivFin.symm (fun i : T => f i)).symm

omit [DecidableEq G] in
theorem exists_halving (hN : 1 < Fintype.card G) {m : ℕ} (s : Fin m → G) (w : Fin m → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hk : 2 ≤ (univ.filter fun i => w i ≠ 0).card) :
    ∃ w'' : Fin m → ℝ, (∀ i, 0 ≤ w'' i) ∧ (∀ i, w i = 0 → w'' i = 0) ∧
      ((univ.filter fun i => w'' i ≠ 0).card : ℝ) ≤
        127 / 128 * (univ.filter fun i => w i ≠ 0).card ∧
      ∀ d : G → ℝ, IsNegativeType d →
        |∑ i, w'' i * d (s i) - ∑ i, w i * d (s i)| ≤
          2 ^ 27 * √(Real.log (Fintype.card G) / (univ.filter fun i => w i ≠ 0).card) *
            ∑ i, w i * d (s i) := by
  classical
  set T := univ.filter fun i => w i ≠ 0
  set e := T.equivFin.symm with he
  have hpos : ∀ j, 0 < w (e j) := fun j => by
    have h := (mem_filter.mp (e j).2).2
    exact lt_of_le_of_ne (hw _) (Ne.symm h)
  obtain ⟨x, hx, hxc, hxd⟩ := exists_step hk (fun j => s (e j)) hpos hN
  set y : Fin m → ℝ := fun i => if h : i ∈ T then x (T.equivFin ⟨i, h⟩) else 0 with hy
  have hye : ∀ j, y (e j) = x j := fun j => by
    simp only [hy, he]
    simp
  have hx1 : ∀ j, 0 ≤ 1 + x j := fun j => by rcases hx j with h | h | h <;> rw [h] <;> norm_num
  have hy1 : ∀ i, 0 ≤ 1 + y i := fun i => by
    by_cases h : i ∈ T
    · simp only [hy, h, dite_true]; exact hx1 _
    · simp only [hy, h, dite_false]; norm_num
  have hoff : ∀ i, i ∉ T → w i = 0 := fun i h => by
    by_contra hne
    exact h (mem_filter.mpr ⟨mem_univ _, hne⟩)
  have hsumT : ∀ f : Fin m → ℝ, (∀ i, i ∉ T → f i = 0) →
      ∑ i, f i = ∑ j : Fin T.card, f (e j) := fun f hf =>
    (sum_subset (subset_univ T) fun i _ hi => hf i hi).symm.trans
      (sum_finset_eq_sum_equivFin T f)
  refine ⟨fun i => (1 + y i) * w i, fun i => mul_nonneg (hy1 i) (hw i),
    fun i h => by simp [h], ?_, fun d hd => ?_⟩
  · have hsub : (univ.filter fun i => (1 + y i) * w i ≠ 0) ⊆ T := by
      intro i hi
      by_contra hn
      exact (mem_filter.mp hi).2 (by rw [hoff i hn, mul_zero])
    have hc : ((univ.filter fun i => (1 + y i) * w i ≠ 0).card : ℝ) =
        ∑ j : Fin T.card, if x j ≠ -1 then 1 else 0 := by
      rw [natCast_card_filter, hsumT (fun i => if (1 + y i) * w i ≠ 0 then (1 : ℝ) else 0)
        (fun i hi => by simp [hoff i hi])]
      refine sum_congr rfl fun j _ => ?_
      rw [hye j]
      have hwj := (hpos j).ne'
      by_cases h : x j = -1
      · simp [h]
      · have : 1 + x j ≠ 0 := fun h0 => h (by linarith)
        simp [h, this, hwj]
    have hcount : (∑ j : Fin T.card, if x j ≠ -1 then (1 : ℝ) else 0) =
        T.card - ((univ : Finset (Fin T.card)).filter fun j => x j = -1).card := by
      rw [← natCast_card_filter]
      have := card_filter_add_card_filter_not (s := (univ : Finset (Fin T.card)))
        (fun j => x j = -1)
      simp only [card_univ, Fintype.card_fin] at this
      rw [eq_sub_iff_add_eq, add_comm]
      exact_mod_cast this
    rw [hc, hcount]
    linarith
  · have hE : ∑ i, (1 + y i) * w i * d (s i) - ∑ i, w i * d (s i) =
        ∑ j : Fin T.card, x j * (w (e j) * d (s (e j))) := by
      rw [← sum_sub_distrib]
      rw [hsumT _ (fun i hi => by simp [hoff i hi])]
      refine sum_congr rfl fun j _ => ?_
      rw [hye j]
      ring
    have hW : ∑ i, w i * d (s i) = ∑ j : Fin T.card, w (e j) * d (s (e j)) :=
      hsumT _ fun i hi => by simp [hoff i hi]
    rw [hE, hW]
    exact hxd d hd

end B0088
