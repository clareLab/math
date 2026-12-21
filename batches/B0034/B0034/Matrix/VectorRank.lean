module

public import B0034.Comb.Main
public import B0034.Basic.Rank
public import Mathlib.LinearAlgebra.Dimension.RankNullity

@[expose] public section

namespace B0034

open Finset Matrix B0034.Statements

universe v

variable {K : Type*} [Field K] {n : ℕ}

def vecFamily (A : Matrix (Fin n) (Fin n) K) : Fin n ⊕ Fin n → (Fin n → K) :=
  Sum.elim A.row fun j => Pi.single j 1

noncomputable def vecRank (A : Matrix (Fin n) (Fin n) K) (X : Finset (Fin n ⊕ Fin n)) : ℕ :=
  Module.finrank K (Submodule.span K (vecFamily A '' (X : Set (Fin n ⊕ Fin n))))

theorem vecRank_le_card (A : Matrix (Fin n) (Fin n) K) (X : Finset (Fin n ⊕ Fin n)) :
    vecRank A X ≤ X.card := by
  classical
  have h := finrank_span_finset_le_card (R := K) (X.image (vecFamily A))
  rw [coe_image] at h
  exact h.trans card_image_le

theorem vecRank_mono (A : Matrix (Fin n) (Fin n) K) {X Y : Finset (Fin n ⊕ Fin n)}
    (h : X ⊆ Y) : vecRank A X ≤ vecRank A Y :=
  Submodule.finrank_mono (Submodule.span_mono (Set.image_mono (coe_subset.mpr h)))

theorem vecRank_submod (A : Matrix (Fin n) (Fin n) K) (X Y : Finset (Fin n ⊕ Fin n)) :
    vecRank A (X ∩ Y) + vecRank A (X ∪ Y) ≤ vecRank A X + vecRank A Y := by
  unfold vecRank
  have h1 : Submodule.span K (vecFamily A '' ↑(X ∩ Y)) ≤
      Submodule.span K (vecFamily A '' ↑X) ⊓ Submodule.span K (vecFamily A '' ↑Y) :=
    le_inf (Submodule.span_mono (Set.image_mono (coe_subset.mpr inter_subset_left)))
      (Submodule.span_mono (Set.image_mono (coe_subset.mpr inter_subset_right)))
  have h2 : Submodule.span K (vecFamily A '' ↑(X ∪ Y)) =
      Submodule.span K (vecFamily A '' ↑X) ⊔ Submodule.span K (vecFamily A '' ↑Y) := by
    rw [coe_union, Set.image_union, Submodule.span_union]
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span K (vecFamily A '' ↑X))
    (Submodule.span K (vecFamily A '' ↑Y))
  have h4 := Submodule.finrank_mono h1
  rw [h2]
  omega

noncomputable def vecRankFn (A : Matrix (Fin n) (Fin n) K) : RankFn (Fin n ⊕ Fin n) where
  r := vecRank A
  r_le_card := vecRank_le_card A
  r_mono := fun _ _ h => vecRank_mono A h
  r_submod := vecRank_submod A

theorem finrank_map_add_finrank_inf_ker {V W : Type v} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [AddCommGroup W] [Module K W] (f : V →ₗ[K] W)
    (p : Submodule K V) :
    Module.finrank K (p.map f) + Module.finrank K (p ⊓ LinearMap.ker f : Submodule K V) =
      Module.finrank K p := by
  have h := LinearMap.rank_map_add_rank_inf_ker f p
  rw [← Module.finrank_eq_rank, ← Module.finrank_eq_rank, ← Module.finrank_eq_rank] at h
  exact_mod_cast h

theorem vecRank_disjSum (A : Matrix (Fin n) (Fin n) K) (I J : Finset (Fin n)) :
    vecRank A (I.disjSum J) =
      J.card + (A.submatrix ((↑) : I → Fin n) ((↑) : ↥Jᶜ → Fin n)).rank := by
  classical
  obtain ⟨π, hπ⟩ : ∃ π : (Fin n → K) →ₗ[K] (↥Jᶜ → K),
      π = LinearMap.funLeft K K ((↑) : ↥Jᶜ → Fin n) := ⟨_, rfl⟩
  have hπv : ∀ (v : Fin n → K) (i : ↥Jᶜ), π v i = v i := fun v i => by
    rw [hπ]
    rfl
  have hker : LinearMap.ker π = Submodule.span K
      ((fun j : Fin n => (Pi.single j (1 : K) : Fin n → K)) '' (J : Set (Fin n))) := by
    apply le_antisymm
    · intro v hv
      rw [LinearMap.mem_ker] at hv
      have hv' : ∀ j, j ∉ J → v j = 0 := fun j hj => by
        rw [← hπv v ⟨j, mem_compl.mpr hj⟩, hv, Pi.zero_apply]
      rw [pi_eq_sum_univ' v]
      refine Submodule.sum_mem _ fun j _ => ?_
      by_cases hj : j ∈ J
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)
      · rw [hv' j hj, zero_smul]
        exact Submodule.zero_mem _
    · rw [Submodule.span_le]
      rintro _ ⟨j, hj, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      funext i
      rw [hπv, Pi.zero_apply]
      have hne : (i : Fin n) ≠ j := fun h => mem_compl.mp i.2 (h ▸ hj)
      exact Pi.single_eq_of_ne hne 1
  have hsurj : Function.Surjective π := by
    rw [hπ]
    exact LinearMap.funLeft_surjective_of_injective K K _ Subtype.val_injective
  have hrn := LinearMap.finrank_range_add_finrank_ker π
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hrn
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, card_compl,
    Fintype.card_fin] at hrn
  have hJ := card_finset_fin_le J
  have hV : Submodule.span K (vecFamily A '' ↑(I.disjSum J)) =
      Submodule.span K (A.row '' (I : Set (Fin n))) ⊔ LinearMap.ker π := by
    rw [vecFamily, image_disjSum, Submodule.span_union, hker]
  have hmapV : (Submodule.span K (A.row '' (I : Set (Fin n))) ⊔ LinearMap.ker π).map π =
      (Submodule.span K (A.row '' (I : Set (Fin n)))).map π := by
    apply le_antisymm
    · rw [Submodule.map_le_iff_le_comap]
      exact sup_le (Submodule.le_comap_map π _) (LinearMap.ker_le_comap π)
    · exact Submodule.map_mono le_sup_left
  have himg : π '' (A.row '' (I : Set (Fin n))) =
      Set.range (A.submatrix ((↑) : I → Fin n) ((↑) : ↥Jᶜ → Fin n)).row := by
    ext v
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      exact ⟨⟨i, hi⟩, funext fun j => (hπv _ j).symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨A.row i, ⟨i, i.2, rfl⟩, funext fun j => hπv _ j⟩
  have hle : LinearMap.ker π ≤ Submodule.span K (A.row '' (I : Set (Fin n))) ⊔ LinearMap.ker π :=
    le_sup_right
  have key := finrank_map_add_finrank_inf_ker π
    (Submodule.span K (A.row '' (I : Set (Fin n))) ⊔ LinearMap.ker π)
  rw [inf_of_le_right hle, hmapV, Submodule.map_span, himg,
    ← Matrix.rank_eq_finrank_span_row] at key
  unfold vecRank
  rw [hV]
  omega

theorem rank_submatrix_univ (A : Matrix (Fin n) (Fin n) K) :
    (A.submatrix ((↑) : ↥(univ : Finset (Fin n)) → Fin n)
      ((↑) : ↥(∅ : Finset (Fin n))ᶜ → Fin n)).rank = A.rank := by
  have : A.submatrix ((↑) : ↥(univ : Finset (Fin n)) → Fin n)
      ((↑) : ↥(∅ : Finset (Fin n))ᶜ → Fin n) =
      A.submatrix (Equiv.subtypeUnivEquiv mem_univ)
        (Equiv.subtypeUnivEquiv fun x => mem_compl.mpr (notMem_empty x)) := rfl
  rw [this, Matrix.rank_submatrix]

noncomputable def vecTwoBases (A : Matrix (Fin n) (Fin n) K) (hA : IsUnit A) : TwoBases n where
  toRankFn := vecRankFn A
  r_inl := by
    show vecRank A ((univ : Finset (Fin n)).disjSum ∅) = n
    rw [vecRank_disjSum, card_empty, zero_add, rank_submatrix_univ, Matrix.rank_of_isUnit A hA,
      Fintype.card_fin]
  r_inr := by
    show vecRank A ((∅ : Finset (Fin n)).disjSum univ) = n
    rw [vecRank_disjSum, card_univ, Fintype.card_fin]
    have h := Matrix.rank_le_card_height (A.submatrix ((↑) : ↥(∅ : Finset (Fin n)) → Fin n)
      ((↑) : ↥(univ : Finset (Fin n))ᶜ → Fin n))
    rw [Fintype.card_coe, card_empty] at h
    omega
  r_univ := by
    show vecRank A univ = n
    rw [← univ_disjSum_univ, vecRank_disjSum, card_univ, Fintype.card_fin]
    have h := Matrix.rank_le_card_width (A.submatrix ((↑) : ↥(univ : Finset (Fin n)) → Fin n)
      ((↑) : ↥(univ : Finset (Fin n))ᶜ → Fin n))
    have h0 : (univ : Finset (Fin n))ᶜ.card = 0 := by rw [compl_univ, card_empty]
    rw [Fintype.card_coe, h0] at h
    omega

theorem vecTwoBases_isBase_iff (A : Matrix (Fin n) (Fin n) K) (hA : IsUnit A)
    (I J : Finset (Fin n)) : (vecTwoBases A hA).IsBase (I.disjSum Jᶜ) ↔ minor A I J ≠ 0 := by
  have hr : (vecTwoBases A hA).r (I.disjSum Jᶜ) =
      Jᶜ.card + (A.submatrix ((↑) : I → Fin n) ((↑) : J → Fin n)).rank := by
    show vecRank A (I.disjSum Jᶜ) = _
    rw [vecRank_disjSum, compl_compl]
  have hu : (vecTwoBases A hA).r univ = n := (vecTwoBases A hA).r_univ
  rw [minor_ne_zero_iff]
  unfold RankFn.IsBase RankFn.Indep
  rw [hr, hu, card_disjSum, card_compl, Fintype.card_fin]
  have hJ := card_finset_fin_le J
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> omega
  · rintro ⟨h1, h2⟩
    constructor <;> omega

theorem vecTwoBases_numBases (A : Matrix (Fin n) (Fin n) K) (hA : IsUnit A) :
    (vecTwoBases A hA).numBases = minorCount A := by
  rw [TwoBases.numBases_eq_card, minorCount]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun p => vecTwoBases_isBase_iff A hA p.1 p.2)

theorem exists_perm_cutRank_le (A : Matrix (Fin n) (Fin n) K) (hA : IsUnit A) :
    ∃ σ : Equiv.Perm (Fin n), ∀ I : Finset (Fin n),
      (((A.submatrix id σ).submatrix ((↑) : I → Fin n) ((↑) : ↥Iᶜ → Fin n)).rank : ℝ) ≤
        312 * (Real.logb 2 (minorCount A) - n) := by
  obtain ⟨-, σ, hσ⟩ := (vecTwoBases A hA).exists_perm
  refine ⟨σ, fun I => ?_⟩
  have h := hσ I
  have hρ : (vecTwoBases A hA).ρ I (I.map σ.toEmbedding) = I.card +
      ((A.submatrix id σ).submatrix ((↑) : I → Fin n) ((↑) : ↥Iᶜ → Fin n)).rank := by
    show vecRank A (I.disjSum (I.map σ.toEmbedding)) = _
    rw [vecRank_disjSum, card_map]
    congr 1
    let e : ↥Iᶜ ≃ ↥(I.map σ.toEmbedding)ᶜ := σ.subtypeEquiv fun i => by simp
    have he : (A.submatrix id σ).submatrix ((↑) : I → Fin n) ((↑) : ↥Iᶜ → Fin n) =
        (A.submatrix ((↑) : I → Fin n) ((↑) : ↥(I.map σ.toEmbedding)ᶜ → Fin n)).submatrix
          (Equiv.refl _) e := by
      ext i j
      rfl
    rw [he, Matrix.rank_submatrix]
  unfold TwoBases.s at h
  rw [hρ, vecTwoBases_numBases] at h
  push_cast at h
  linarith

end B0034
