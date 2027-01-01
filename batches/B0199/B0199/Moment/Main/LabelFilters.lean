module

public import B0199.Moment.Main.MatchingSets

@[expose] public section

noncomputable section

namespace B0199.Moment

open B0198.Arithmetic B0198.Twists B0199.Cyclic NumberField Topology Filter

variable {D : Datum}

def labelFilter {F : Type} [Field F] [NumberField F] (H : ℝ) {P : Finset (PrimeIdeal F)}
    {V : Type} (a : PrimeIdeal F → V → Prop) : Set (P → V) :=
  {s | ∀ i : P, IsLargePrime H i.1 → a i.1 (s i)}

open scoped Classical in
def offMatchingOn (d : LowDatum D) (H : ℝ) (P : Finset (PrimeIdeal D.F))
    (γ : PrimeIdeal D.F → ZMod D.p) (Dstar : ℝ)
    (a : PrimeIdeal D.F → Residue D d.lattice 1 → Prop)
    (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod D.p) : ℝ :=
  ∑ s ∈ (Set.toFinite (fullLabels d H P γ zS)).toFinset.filter (fun s => s ∈ labelFilter H a),
    ∑ l ∈ (dualTuples d H P).filter (fun l => l ∉ matchingSet d H P γ Dstar s),
      (ZMod.stdAddChar (∑ i, l i (secondValue d γ zS i.1 s)) : ℂ).re

open scoped Classical in
theorem offMatchingOn_true (d : LowDatum D) (H : ℝ) (P : Finset (PrimeIdeal D.F))
    (γ : PrimeIdeal D.F → ZMod D.p) (Dstar : ℝ)
    (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod D.p) :
    offMatchingOn d H P γ Dstar (fun _ _ => True) zS = offMatching d H P γ Dstar zS := by
  unfold offMatchingOn offMatching
  rw [Finset.filter_true_of_mem fun s _ i _ => trivial]

set_option linter.deprecated false in
open scoped Classical in
theorem card_labelSet_filter_mul_le (d : LowDatum D) (H : ℝ) (P : Finset (PrimeIdeal D.F))
    (γ : PrimeIdeal D.F → ZMod D.p) (Dstar : ℝ)
    (a : PrimeIdeal D.F → Residue D d.lattice 1 → Prop)
    (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod D.p) :
    ((labelSet d H P γ zS ∩ labelFilter H a).ncard : ℝ) *
        ∏ i : LargePosition H P, (kernelCard d i.1.1 : ℝ) ≤
      ∑ s ∈ (Set.toFinite (fullLabels d H P γ zS)).toFinset.filter
          (fun s => s ∈ labelFilter H a),
        (((dualTuples d H P).filter fun l => l ∈ matchingSet d H P γ Dstar s).card : ℝ) +
      offMatchingOn d H P γ Dstar a zS := by
  have h := card_conditions_le_matching_p (residue_one_p_smul d.lattice)
    ((Set.toFinite (fullLabels d H P γ zS)).toFinset.filter (fun s => s ∈ labelFilter H a))
    (fun i : LargePosition H P => (frobeniusMap d i.1.1).range)
    (fun i s => secondValue d γ zS i.1 s) (matchingSet d H P γ Dstar)
  have e : (labelSet d H P γ zS ∩ labelFilter H a).ncard =
      (((Set.toFinite (fullLabels d H P γ zS)).toFinset.filter
        (fun s => s ∈ labelFilter H a)).filter fun s => ∀ i : LargePosition H P,
          secondValue d γ zS i.1 s ∈ (frobeniusMap d i.1.1).range).card := by
    rw [← Set.ncard_coe_finset, labelSet_eq, Finset.coe_filter]
    congr 1
    ext s
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Finset.mem_filter, Set.Finite.mem_toFinset]
    tauto
  have hk : ∀ i : LargePosition H P,
      ((annFinset D.p (frobeniusMap d i.1.1).range).card : ℝ) = (kernelCard d i.1.1 : ℝ) :=
    fun i => by rw [card_annFinset_range (residue_one_p_smul d.lattice)]; rfl
  rw [e]
  simp only [← hk]
  unfold offMatchingOn dualTuples
  convert h

theorem card_full_filter_le_sum_labelSet (hfib : Arith.CharacterFibres)
    (hbig : Arith.EnlargedSetSpec) (hsec : Local.SectionFamiliesP)
    (htg : Local.TameGeneratorP) (hcount : Arith.CocycleCountP) (d : LowDatum D) (H : ℝ)
    (χ : PChar D.p D.F D.L) (a : PrimeIdeal D.F → Residue D d.lattice 1 → Prop) :
    {θ | θ ∈ representatives D d.lattice 2 χ ∧
      (∀ g, residueMap D d.lattice (show 1 ≤ 2 by norm_num) (θ g) = d.column g) ∧
      IsFull d 2 H χ θ ∧ ∀ q ∈ largePrimes D H χ, a q (inertiaLabel D d.lattice 2 θ χ q)}.ncard ≤
    ∑ zS ∈ (extendedCocycles_finite d hcount hbig).toFinset,
      (labelSet d H (supportFinset D χ) (inertiaCoordinate χ) zS ∩ labelFilter H a).ncard := by
  classical
  have hT := lattice_stable d
  have : Finite (Residue D d.lattice 1) := residue_finite hT 1
  set Zf := (extendedCocycles_finite d hcount hbig).toFinset
  let f : (Gal(D.L/D.F) → Residue D d.lattice 2) →
      (Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod D.p) ×
        (supportFinset D χ → Residue D d.lattice 1) :=
    fun θ => (unramifiedComponent d χ θ, fun q => inertiaLabel D d.lattice 2 θ χ q.1)
  let C : (Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod D.p) →
      Finset (supportFinset D χ → Residue D d.lattice 1) := fun zS =>
    (Set.toFinite (labelSet d H (supportFinset D χ) (inertiaCoordinate χ) zS ∩
      labelFilter H a)).toFinset
  let t := Zf.biUnion fun zS => (C zS).image (Prod.mk zS)
  calc _ ≤ t.card := by
        rw [← Set.ncard_coe_finset]
        refine Set.ncard_le_ncard_of_injOn f ?_ ?_
        · rintro θ ⟨hθ, hcol, hfull, ha⟩
          rw [Finset.mem_coe, Finset.mem_biUnion]
          have hU := isUnramifiedCocycle_unramifiedComponent hfib hbig hsec htg hθ hcol
          refine ⟨unramifiedComponent d χ θ,
            (extendedCocycles_finite d hcount hbig).mem_toFinset.2 hU,
            Finset.mem_image.2 ⟨_, (Set.toFinite _).mem_toFinset.2
              ⟨mem_labelSet hfib hbig hθ hcol hfull, fun i hi => ?_⟩, rfl⟩⟩
          exact ha i.1 ((mem_largePrimes_iff hfib hbig i.2).2 hi)
        · rintro θ ⟨hθ, hcol, -⟩ θ' ⟨hθ', hcol', -⟩ e
          apply extendedCocycle_eq_iff hcol hcol'
          have e₁ : unramifiedComponent d χ θ = unramifiedComponent d χ θ' :=
            congrArg Prod.fst e
          have e₂ : (fun q : supportFinset D χ => inertiaLabel D d.lattice 2 θ χ q.1) =
              fun q => inertiaLabel D d.lattice 2 θ' χ q.1 := congrArg Prod.snd e
          funext g
          rw [extendedCocycle_eq_add d χ θ g, extendedCocycle_eq_add d χ θ' g, e₁,
            sectionSum_eq hfib hbig hθ hcol, sectionSum_eq hfib hbig hθ' hcol']
          congr 1
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [congrFun e₂ q]
    _ ≤ ∑ zS ∈ Zf, (C zS).card :=
        Finset.card_biUnion_le.trans (Finset.sum_le_sum fun zS _ => Finset.card_image_le)
    _ = _ := Finset.sum_congr rfl fun zS _ => (Set.ncard_eq_toFinset_card _ _).symm

end B0199.Moment
