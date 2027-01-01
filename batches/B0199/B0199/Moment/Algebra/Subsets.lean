module

public import B0199.Moment.Algebra.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum

public section

namespace B0199.Moment.Algebra

open Finset

variable {S : Type} [DecidableEq S]

theorem sum_powerset_sdiff_neg_one {R : Type} [CommRing R] (E : Finset S) :
    ∑ U ∈ E.powerset, (-1 : R) ^ (E \ U).card = if E = ∅ then 1 else 0 := by
  have h : ∑ U ∈ E.powerset, (-1 : R) ^ (E \ U).card = ∑ U ∈ E.powerset, (-1 : R) ^ U.card := by
    refine Finset.sum_nbij' (fun U => E \ U) (fun U => E \ U) ?_ ?_ ?_ ?_ ?_
    · intro U _
      simp
    · intro U _
      simp
    · intro U hU
      simp only [mem_powerset] at hU
      exact Finset.sdiff_sdiff_eq_self hU
    · intro U hU
      simp only [mem_powerset] at hU
      exact Finset.sdiff_sdiff_eq_self hU
    · intro U _
      rfl
  rw [h]
  have e := congrArg (Int.cast : ℤ → R) (Finset.sum_powerset_neg_one_pow_card (x := E))
  push_cast at e
  rw [e]

theorem sum_superset_neg_one {R : Type} [CommRing R] {W V : Finset S} (h : W ⊆ V) :
    ∑ T ∈ V.powerset with W ⊆ T, (-1 : R) ^ (V \ T).card = if W = V then 1 else 0 := by
  have e : ∑ T ∈ V.powerset with W ⊆ T, (-1 : R) ^ (V \ T).card =
      ∑ U ∈ (V \ W).powerset, (-1 : R) ^ ((V \ W) \ U).card := by
    refine Finset.sum_nbij' (fun T => T \ W) (fun U => U ∪ W) ?_ ?_ ?_ ?_ ?_
    · intro T hT
      simp only [mem_filter, mem_powerset] at hT
      simp only [mem_powerset]
      exact sdiff_subset_sdiff hT.1 le_rfl
    · intro U hU
      simp only [mem_powerset] at hU
      simp only [mem_filter, mem_powerset]
      exact ⟨union_subset (hU.trans sdiff_subset) h, subset_union_right⟩
    · intro T hT
      simp only [mem_filter, mem_powerset] at hT
      exact sdiff_union_of_subset hT.2
    · intro U hU
      simp only [mem_powerset] at hU
      rw [union_sdiff_right]
      exact sdiff_eq_self_of_disjoint (disjoint_of_subset_left hU disjoint_sdiff_self_left)
    · intro T hT
      simp only [mem_filter, mem_powerset] at hT
      congr 2
      ext x
      simp only [mem_sdiff]
      constructor
      · rintro ⟨hv, ht⟩
        exact ⟨⟨hv, fun hw => ht (hT.2 hw)⟩, fun ⟨h1, _⟩ => ht h1⟩
      · rintro ⟨⟨hv, hw⟩, ht⟩
        exact ⟨hv, fun h1 => ht ⟨h1, hw⟩⟩
  rw [e, sum_powerset_sdiff_neg_one]
  congr 1
  apply propext
  rw [sdiff_eq_empty_iff_subset]
  exact ⟨fun h' => le_antisymm h h', fun h' => h'.symm ▸ le_rfl⟩

theorem powerset_eq_filter [Fintype S] (T : Finset S) :
    T.powerset = univ.filter (· ⊆ T) := by
  ext J
  simp

theorem sum_powerset_eq_sum_ite [Fintype S] {M : Type} [AddCommMonoid M] (T : Finset S)
    (f : Finset S → M) :
    ∑ J ∈ T.powerset, f J = ∑ J, if J ⊆ T then f J else 0 := by
  rw [powerset_eq_filter, sum_filter]

theorem sum_univ_superset_neg_one [Fintype S] {R : Type} [CommRing R] (W : Finset S) :
    ∑ T : Finset S, (if W ⊆ T then (-1 : R) ^ (univ \ T).card else 0) =
      if W = univ then 1 else 0 := by
  rw [← sum_filter, ← sum_superset_neg_one (subset_univ W)]
  congr 1

theorem sum_powerset_compl {M : Type} [AddCommMonoid M] (T : Finset S)
    (f : Finset S → M) : ∑ J ∈ T.powerset, f J = ∑ J ∈ T.powerset, f (T \ J) := by
  refine Finset.sum_nbij' (fun U => T \ U) (fun U => T \ U) ?_ ?_ ?_ ?_ ?_
  · intro U _
    simp
  · intro U _
    simp
  · intro U hU
    simp only [mem_powerset] at hU
    exact Finset.sdiff_sdiff_eq_self hU
  · intro U hU
    simp only [mem_powerset] at hU
    exact Finset.sdiff_sdiff_eq_self hU
  · intro U hU
    simp only [mem_powerset] at hU
    rw [Finset.sdiff_sdiff_eq_self hU]

theorem sum_univ_compl [Fintype S] {M : Type} [AddCommMonoid M] (f : Finset S → M) :
    ∑ J : Finset S, f J = ∑ J : Finset S, f (univ \ J) := by
  have := sum_powerset_compl (univ : Finset S) f
  rwa [powerset_univ] at this

def cubeEquiv [Fintype S] : Cube S ≃ Finset S where
  toFun := cornerSet
  invFun U := fun s => decide (s ∈ U)
  left_inv ε := by
    funext s
    simp [cornerSet]
  right_inv U := by
    ext s
    simp [cornerSet]

theorem sum_cube [Fintype S] {M : Type} [AddCommMonoid M] (f : Cube S → M) :
    ∑ ε : Cube S, f ε = ∑ U : Finset S, f (cubeEquiv.symm U) :=
  (Equiv.sum_comp cubeEquiv.symm f).symm

theorem cornerSet_symm [Fintype S] (U : Finset S) : cornerSet (cubeEquiv.symm U) = U :=
  cubeEquiv.right_inv U

theorem mobius_eq [Fintype S] {M : Type} [AddCommGroup M] (X : Cube S → M) (J : Finset S) :
    mobius X J = ∑ U ∈ J.powerset, ((-1 : ℤ) ^ (J \ U).card) • X (cubeEquiv.symm U) := by
  rw [mobius, sum_filter, sum_cube,
    sum_powerset_eq_sum_ite]
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [cornerSet_symm]
  split_ifs with h
  · rw [card_sdiff_of_subset h]
  · rfl

theorem sum_superset_neg_one_left {R : Type} [CommRing R] {W V : Finset S} (h : W ⊆ V) :
    ∑ T ∈ V.powerset with W ⊆ T, (-1 : R) ^ (T \ W).card = if W = V then 1 else 0 := by
  have e : ∑ T ∈ V.powerset with W ⊆ T, (-1 : R) ^ (T \ W).card =
      ∑ U ∈ (V \ W).powerset, (-1 : R) ^ U.card := by
    refine Finset.sum_nbij' (fun T => T \ W) (fun U => U ∪ W) ?_ ?_ ?_ ?_ ?_
    · intro T hT
      simp only [mem_filter, mem_powerset] at hT
      simp only [mem_powerset]
      exact sdiff_subset_sdiff hT.1 le_rfl
    · intro U hU
      simp only [mem_powerset] at hU
      simp only [mem_filter, mem_powerset]
      exact ⟨union_subset (hU.trans sdiff_subset) h, subset_union_right⟩
    · intro T hT
      simp only [mem_filter, mem_powerset] at hT
      exact sdiff_union_of_subset hT.2
    · intro U hU
      simp only [mem_powerset] at hU
      rw [union_sdiff_right]
      exact sdiff_eq_self_of_disjoint (disjoint_of_subset_left hU disjoint_sdiff_self_left)
    · intro T _
      rfl
  rw [e]
  have e2 := congrArg (Int.cast : ℤ → R) (Finset.sum_powerset_neg_one_pow_card (x := V \ W))
  push_cast at e2
  rw [e2]
  congr 1
  apply propext
  rw [sdiff_eq_empty_iff_subset]
  exact ⟨fun h' => le_antisymm h h', fun h' => h'.symm ▸ le_rfl⟩

theorem sum_powerset_ite {M : Type} [AddCommMonoid M] {U K : Finset S} (h : K ⊆ U)
    (g : Finset S → M) :
    ∑ V ∈ K.powerset, g V = ∑ V ∈ U.powerset, if V ⊆ K then g V else 0 := by
  rw [← sum_filter]
  congr 1
  ext V
  simp only [mem_powerset, mem_filter]
  exact ⟨fun hv => ⟨hv.trans h, hv⟩, fun hv => hv.2⟩

set_option linter.deprecated false in
theorem cube_eq_sum_mobius [Fintype S] {M : Type} [AddCommGroup M] (X : Cube S → M)
    (ε : Cube S) : X ε = ∑ K ∈ (cornerSet ε).powerset, mobius X K := by
  simp_rw [mobius_eq]
  rw [sum_congr rfl (fun K hK => sum_powerset_ite (mem_powerset.mp hK) _), sum_comm]
  have e : ∀ V ∈ (cornerSet ε).powerset,
      (∑ K ∈ (cornerSet ε).powerset,
        if V ⊆ K then ((-1 : ℤ) ^ (K \ V).card) • X (cubeEquiv.symm V) else 0) =
      (if V = cornerSet ε then (1 : ℤ) else 0) • X (cubeEquiv.symm V) := by
    intro V hV
    rw [← sum_filter, ← sum_smul, sum_superset_neg_one_left (mem_powerset.mp hV)]
  rw [sum_congr rfl e]
  simp_rw [ite_smul, one_smul, zero_smul]
  rw [sum_ite_eq', if_pos (mem_powerset_self _)]
  congr 1
  exact (cubeEquiv.left_inv ε).symm

set_option linter.deprecated false in
theorem mobius_product [Fintype S] {M : Type} [AddCommGroup M] (f : Finset S → Finset S → M)
    (J : Finset S) :
    mobius (fun ε => ∑ K ∈ (cornerSet ε).powerset, ∑ K' ∈ (cornerSet ε).powerset, f K K') J =
      ∑ K ∈ J.powerset, ∑ K' ∈ J.powerset with K ∪ K' = J, f K K' := by
  rw [mobius_eq]
  simp_rw [cornerSet_symm]
  have e1 : ∀ U ∈ J.powerset, ((-1 : ℤ) ^ (J \ U).card) •
      ∑ K ∈ U.powerset, ∑ K' ∈ U.powerset, f K K' =
      ∑ K ∈ J.powerset, ∑ K' ∈ J.powerset,
        if K ∪ K' ⊆ U then ((-1 : ℤ) ^ (J \ U).card) • f K K' else 0 := by
    intro U hU
    rw [mem_powerset] at hU
    rw [sum_powerset_ite hU, smul_sum]
    refine sum_congr rfl fun K _ => ?_
    by_cases hK : K ⊆ U
    · rw [if_pos hK, sum_powerset_ite hU, smul_sum]
      refine sum_congr rfl fun K' _ => ?_
      by_cases hK' : K' ⊆ U
      · rw [if_pos hK', if_pos (union_subset hK hK')]
      · rw [if_neg hK', smul_zero, if_neg (fun h => hK' (subset_union_right.trans h))]
    · rw [if_neg hK, smul_zero]
      refine (sum_eq_zero fun K' _ => ?_).symm
      rw [if_neg (fun h => hK (subset_union_left.trans h))]
  rw [sum_congr rfl e1, sum_comm]
  refine sum_congr rfl fun K hK => ?_
  rw [sum_comm, sum_filter]
  refine sum_congr rfl fun K' hK' => ?_
  rw [mem_powerset] at hK hK'
  rw [sum_ite, sum_const_zero, add_zero, ← sum_smul]
  rw [show (∑ x ∈ J.powerset with K ∪ K' ⊆ x, (-1 : ℤ) ^ (J \ x).card) =
    if K ∪ K' = J then 1 else 0 from sum_superset_neg_one (union_subset hK hK')]
  split_ifs <;> simp

end B0199.Moment.Algebra
