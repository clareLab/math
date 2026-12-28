module

public import B0034.Comb.Main
public import B0034.Statements.Main

@[expose] public section

namespace B0034

open Finset

section Matroid

variable {α : Type*} (M : Matroid α) {n : ℕ} (b c : Fin n → α)

theorem eRk_image_le_card (X : Finset (Fin n ⊕ Fin n)) :
    M.eRk (Sum.elim b c '' (X : Set (Fin n ⊕ Fin n))) ≤ (X.card : ℕ∞) :=
  (M.eRk_le_encard _).trans ((Set.encard_image_le _ _).trans
    (Set.encard_coe_eq_coe_finsetCard X).le)

theorem eRk_image_ne_top (X : Finset (Fin n ⊕ Fin n)) :
    M.eRk (Sum.elim b c '' (X : Set (Fin n ⊕ Fin n))) ≠ ⊤ :=
  ne_top_of_le_ne_top (ENat.natCast_ne_top _) (eRk_image_le_card M b c X)

theorem eRk_image_eq (X : Finset (Fin n ⊕ Fin n)) :
    M.eRk (Sum.elim b c '' (X : Set (Fin n ⊕ Fin n))) =
      ((M.eRk (Sum.elim b c '' (X : Set (Fin n ⊕ Fin n)))).toNat : ℕ∞) :=
  (ENat.natCast_toNat (eRk_image_ne_top M b c X)).symm

noncomputable def matroidRankFn (hb : Function.Injective b) (hc : Function.Injective c)
    (hbc : ∀ i j, b i ≠ c j) : RankFn (Fin n ⊕ Fin n) where
  r X := (M.eRk (Sum.elim b c '' (X : Set (Fin n ⊕ Fin n)))).toNat
  r_le_card X := ENat.toNat_le_of_le_natCast (eRk_image_le_card M b c X)
  r_mono X Y h := ENat.toNat_le_toNat (M.eRk_mono (Set.image_mono (coe_subset.mpr h)))
    (eRk_image_ne_top M b c Y)
  r_submod X Y := by
    have hf : Function.Injective (Sum.elim b c) := hb.sumElim hc fun i j => hbc i j
    have h := M.eRk_inter_add_eRk_union_le (Sum.elim b c '' (X : Set (Fin n ⊕ Fin n)))
      (Sum.elim b c '' (Y : Set (Fin n ⊕ Fin n)))
    rw [← Set.image_inter hf, ← Set.image_union, ← coe_inter, ← coe_union] at h
    rw [eRk_image_eq M b c (X ∩ Y), eRk_image_eq M b c (X ∪ Y), eRk_image_eq M b c X,
      eRk_image_eq M b c Y] at h
    exact_mod_cast h

variable {M b c}

theorem encard_range (h : Function.Injective b) : (Set.range b).encard = n := by
  rw [← Set.image_univ, h.injOn.encard_image, Set.encard_univ, ENat.card_eq_coe_fintype_card,
    Fintype.card_fin]

theorem eRank_eq (hb : Function.Injective b) (hB : M.IsBase (Set.range b)) : M.eRank = n := by
  rw [← hB.encard_eq_eRank, encard_range hb]

noncomputable def matroidTwoBases (hb : Function.Injective b) (hc : Function.Injective c)
    (hbc : ∀ i j, b i ≠ c j) (hE : M.E = Set.range b ∪ Set.range c)
    (hB : M.IsBase (Set.range b)) (hC : M.IsBase (Set.range c)) : TwoBases n where
  toRankFn := matroidRankFn M b c hb hc hbc
  r_inl := by
    show (M.eRk (Sum.elim b c '' (((univ : Finset (Fin n)).disjSum ∅ : Finset (Fin n ⊕ Fin n)) :
      Set (Fin n ⊕ Fin n)))).toNat = n
    rw [image_disjSum, coe_univ, coe_empty, Set.image_univ, Set.image_empty, Set.union_empty,
      hB.indep.eRk_eq_encard, encard_range hb, ENat.toNat_natCast]
  r_inr := by
    show (M.eRk (Sum.elim b c '' (((∅ : Finset (Fin n)).disjSum univ : Finset (Fin n ⊕ Fin n)) :
      Set (Fin n ⊕ Fin n)))).toNat = n
    rw [image_disjSum, coe_univ, coe_empty, Set.image_univ, Set.image_empty, Set.empty_union,
      hC.indep.eRk_eq_encard, encard_range hc, ENat.toNat_natCast]
  r_univ := by
    show (M.eRk (Sum.elim b c '' ((univ : Finset (Fin n ⊕ Fin n)) :
      Set (Fin n ⊕ Fin n)))).toNat = n
    rw [← univ_disjSum_univ, image_disjSum, coe_univ, Set.image_univ, Set.image_univ, ← hE,
      M.eRk_ground, eRank_eq hb hB, ENat.toNat_natCast]

variable (hb : Function.Injective b) (hc : Function.Injective c) (hbc : ∀ i j, b i ≠ c j)
  (hE : M.E = Set.range b ∪ Set.range c) (hB : M.IsBase (Set.range b))
  (hC : M.IsBase (Set.range c))

include hb hc hbc hE hB hC

theorem matroidTwoBases_r (X : Finset (Fin n ⊕ Fin n)) :
    (matroidTwoBases hb hc hbc hE hB hC).r X =
      (M.eRk (Sum.elim b c '' (X : Set (Fin n ⊕ Fin n)))).toNat := rfl

theorem matroidTwoBases_ρ (I J : Finset (Fin n)) :
    (matroidTwoBases hb hc hbc hE hB hC).ρ I J = (M.eRk (b '' ↑I ∪ c '' ↑J)).toNat := by
  rw [TwoBases.ρ, matroidTwoBases_r, image_disjSum]

theorem matroidTwoBases_isBase_iff (X : Finset (Fin n ⊕ Fin n)) :
    (matroidTwoBases hb hc hbc hE hB hC).IsBase X ↔
      M.IsBase (Sum.elim b c '' (X : Set (Fin n ⊕ Fin n))) := by
  have hf : Function.Injective (Sum.elim b c) := hb.sumElim hc fun i j => hbc i j
  have hcardX : (Sum.elim b c '' (X : Set (Fin n ⊕ Fin n))).encard = X.card := by
    rw [hf.injOn.encard_image, Set.encard_coe_eq_coe_finsetCard]
  have hfin : (Sum.elim b c '' (X : Set (Fin n ⊕ Fin n))).Finite :=
    (X.finite_toSet).image _
  have huniv : (matroidTwoBases hb hc hbc hE hB hC).r univ = n :=
    (matroidTwoBases hb hc hbc hE hB hC).r_univ
  constructor
  · rintro ⟨hind, hr⟩
    unfold RankFn.Indep at hind
    rw [huniv] at hr
    change (M.eRk _).toNat = X.card at hind
    change (M.eRk _).toNat = n at hr
    have hI : M.Indep (Sum.elim b c '' (X : Set (Fin n ⊕ Fin n))) := by
      rw [Matroid.indep_iff_eRk_eq_encard_of_finite hfin, hcardX, eRk_image_eq M b c X, hind]
    obtain ⟨B, hB', hsub⟩ := hI.exists_isBase_superset
    have hBcard : B.encard = n := by rw [hB'.encard_eq_eRank, eRank_eq hb hB]
    have hXcard : (Sum.elim b c '' (X : Set (Fin n ⊕ Fin n))).encard = n := by
      rw [hcardX, ← hind, hr]
    have heq := hfin.eq_of_subset_of_encard_le hsub (hBcard.trans hXcard.symm).le
    rw [heq]
    exact hB'
  · intro hX
    have hI := hX.indep
    have h1 : M.eRk (Sum.elim b c '' (X : Set (Fin n ⊕ Fin n))) = X.card := by
      rw [hI.eRk_eq_encard, hcardX]
    have h2 : M.eRk (Sum.elim b c '' (X : Set (Fin n ⊕ Fin n))) = n := by
      rw [hI.eRk_eq_encard, hX.encard_eq_eRank, eRank_eq hb hB]
    refine ⟨?_, ?_⟩
    · unfold RankFn.Indep
      change (M.eRk _).toNat = X.card
      rw [h1, ENat.toNat_natCast]
    · rw [huniv]
      change (M.eRk _).toNat = n
      rw [h2, ENat.toNat_natCast]

theorem matroidTwoBases_numBases :
    (matroidTwoBases hb hc hbc hE hB hC).numBases = {S : Set α | M.IsBase S}.ncard := by
  classical
  have hf : Function.Injective (Sum.elim b c) := hb.sumElim hc fun i j => hbc i j
  rw [← Nat.card_coe_set_eq]
  unfold TwoBases.numBases
  refine Nat.card_eq_of_bijective (fun X => ⟨Sum.elim b c '' (X.1 : Set (Fin n ⊕ Fin n)),
    (matroidTwoBases_isBase_iff hb hc hbc hE hB hC X.1).mp X.2⟩) ⟨fun X Y hXY => ?_, fun S => ?_⟩
  · have h : Sum.elim b c '' (X.1 : Set (Fin n ⊕ Fin n)) =
        Sum.elim b c '' (Y.1 : Set (Fin n ⊕ Fin n)) := congrArg Subtype.val hXY
    exact Subtype.ext (coe_injective ((Set.image_injective.mpr hf) h))
  · have hS : S.1 ⊆ Set.range (Sum.elim b c) := by
      rw [Set.Sum.elim_range, ← hE]
      exact Matroid.IsBase.subset_ground S.2
    have himg : Sum.elim b c '' (((Sum.elim b c ⁻¹' S.1).toFinset :
        Finset (Fin n ⊕ Fin n)) : Set (Fin n ⊕ Fin n)) = S.1 := by
      rw [Set.coe_toFinset, Set.image_preimage_eq_of_subset hS]
    refine ⟨⟨(Sum.elim b c ⁻¹' S.1).toFinset, ?_⟩, Subtype.ext himg⟩
    rw [matroidTwoBases_isBase_iff hb hc hbc hE hB hC, himg]
    exact S.2

end Matroid

end B0034
