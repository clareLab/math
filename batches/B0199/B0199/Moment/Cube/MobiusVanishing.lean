module

public import B0199.Moment.Algebra.Defs

@[expose] public section

noncomputable section

namespace B0199.Moment.Cube

open Finset B0199.Moment.Algebra

variable {S M : Type} [Fintype S] [DecidableEq S] [AddCommGroup M]

theorem cornerSet_update_not (ε : Cube S) (s : S) :
    cornerSet (Function.update ε s (!ε s)) =
      if ε s then (cornerSet ε).erase s else insert s (cornerSet ε) := by
  ext i
  by_cases hi : i = s
  · subst hi
    cases h : ε i <;> simp [cornerSet, h]
  · cases h : ε s <;> simp [cornerSet, hi]

theorem mobius_eq_zero_of_indep (X : Cube S → M) (J : Finset S) (s : S) (hs : s ∈ J)
    (hX : ∀ ε b, X (Function.update ε s b) = X ε) : mobius X J = 0 := by
  unfold mobius
  refine Finset.sum_involution (fun ε _ => Function.update ε s (!ε s)) ?_ ?_ ?_ ?_
  · intro ε hε
    have hsub : cornerSet ε ⊆ J := (Finset.mem_filter.mp hε).2
    have hc : (cornerSet ε).card ≤ J.card := Finset.card_le_card hsub
    rw [hX, cornerSet_update_not]
    cases h : ε s
    · have hn : s ∉ cornerSet ε := by simp [cornerSet, h]
      have hlt : (cornerSet ε).card < J.card :=
        Finset.card_lt_card ⟨hsub, fun e => hn (e hs)⟩
      simp only [Bool.false_eq_true, ite_false, Finset.card_insert_of_notMem hn]
      rw [← add_smul]
      convert zero_smul ℤ (X ε) using 2
      obtain ⟨k, hk⟩ : ∃ k, J.card - (cornerSet ε).card = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos
        (Nat.sub_pos_of_lt hlt)).symm⟩
      have : J.card - ((cornerSet ε).card + 1) = k := by omega
      rw [hk, this, pow_succ]
      ring
    · have hm : s ∈ cornerSet ε := by simp [cornerSet, h]
      have hpos := Finset.card_pos.mpr ⟨s, hm⟩
      simp only [ite_true, Finset.card_erase_of_mem hm]
      rw [← add_smul]
      convert zero_smul ℤ (X ε) using 2
      obtain ⟨k, hk⟩ : ∃ k, J.card - ((cornerSet ε).card - 1) = k + 1 :=
        ⟨J.card - (cornerSet ε).card,
        by omega⟩
      have : J.card - (cornerSet ε).card = k := by omega
      rw [hk, this, pow_succ]
      ring
  · intro ε _ _ e
    have := congrFun e s
    simp at this
  · intro ε hε
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hε ⊢
    rw [cornerSet_update_not]
    split_ifs
    · exact (Finset.erase_subset _ _).trans hε
    · exact Finset.insert_subset hs hε
  · intro ε _
    ext i
    by_cases hi : i = s
    · subst hi
      simp
    · simp [Function.update_of_ne hi]

theorem mobius_mem (X : Cube S → M) (J : Finset S) (G : AddSubgroup M) (hX : ∀ ε, X ε ∈ G) :
    mobius X J ∈ G :=
  AddSubgroup.sum_mem _ fun ε _ => AddSubgroup.zsmul_mem _ (hX ε) _

theorem mobius_sub (X Y : Cube S → M) (J : Finset S) :
    mobius (fun ε => X ε - Y ε) J = mobius X J - mobius Y J := by
  simp only [mobius, smul_sub, Finset.sum_sub_distrib]

theorem mobius_empty (X : Cube S → M) : mobius X ∅ = X fun _ => false := by
  unfold mobius
  rw [Finset.sum_eq_single (fun _ => false)]
  · simp [cornerSet]
  · intro ε hε hne
    exfalso
    apply hne
    funext i
    have h := (Finset.mem_filter.mp hε).2
    by_contra hi
    have : i ∈ cornerSet ε := by simpa [cornerSet] using hi
    exact absurd (h this) (Finset.notMem_empty i)
  · intro h
    exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [cornerSet]⟩) h

end B0199.Moment.Cube
