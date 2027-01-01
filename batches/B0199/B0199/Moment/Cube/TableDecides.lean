module

public import B0199.Moment.Cube.LevelTwoCounts

@[expose] public section

noncomputable section

namespace B0199.Moment.Cube

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField Finset

theorem tableDecidesCounts_of_column (hT : Local.TameGeneratorP) (hsecs : Local.SectionFamiliesP)
    (hS : Arith.EnlargedSetSpec) (hL : Main.LowLatticesSpec) (hζ : Main.ZetaSpec)
    (hcols : Main.LowColumnsSpec) (hcf : Arith.CharacterFibres) :
    ∀ (D : Datum) (d : LowDatum D) (m : ℕ) (fr : Shape D d m),
      (∀ s, RecordSplits d (fr.record s)) → ∀ x x' : ActiveTuple m D.F,
      fr.IsAdmissible x → fr.IsAdmissible x' → fr.table x = fr.table x' →
      fullCount d fr.H (fr.twistAt x) = fullCount d fr.H (fr.twistAt x') ∧
      allowedCount D d.lattice (fr.twistAt x) = allowedCount D d.lattice (fr.twistAt x') ∧
      (∀ (k : ℕ) (v : Place D.F), (IsOld (enlargedSet D) v ∨ ∃ q ∈ fr.inactive, v = .inl q) →
        localAllowed D d.lattice k (fr.twistAt x) v =
          localAllowed D d.lattice k (fr.twistAt x') v) ∧
      {ℓ | ∃ θ ∈ representatives D d.lattice 1 (fr.twistAt x), fr.strictLabel 1 x θ = ℓ} =
        {ℓ | ∃ θ ∈ representatives D d.lattice 1 (fr.twistAt x'), fr.strictLabel 1 x' θ = ℓ} ∧
      {ℓ | ∃ θ ∈ representatives D d.lattice 2 (fr.twistAt x),
        (∀ g, residueMap D d.lattice (show 1 ≤ 2 by norm_num) (θ g) = d.column g) ∧
          fr.strictLabel 2 x θ = ℓ} =
        {ℓ | ∃ θ ∈ representatives D d.lattice 2 (fr.twistAt x'),
          (∀ g, residueMap D d.lattice (show 1 ≤ 2 by norm_num) (θ g) = d.column g) ∧
            fr.strictLabel 2 x' θ = ℓ} ∧
      ∀ θ ∈ representatives D d.lattice 2 (fr.twistAt x),
      ∀ θ' ∈ representatives D d.lattice 2 (fr.twistAt x'),
        fr.strictLabel 2 x θ = fr.strictLabel 2 x' θ' →
        (IsFull d 2 fr.H (fr.twistAt x) θ ↔ IsFull d 2 fr.H (fr.twistAt x') θ') := by
  intro D d m fr hrec x x' hadm hadm' htab
  refine ⟨Shape.fullCount_eq hT hsecs hS hL hζ hcols hcf hrec hadm hadm' htab,
    Shape.allowedCount_eq hT hsecs hS hL hζ hcols hcf hadm hadm' hrec htab,
    fun k v hv => fr.localAllowed_eq_of_table (hsecs D d).2.2.2.2.1 hT hS hadm hadm' hrec htab k
      v hv,
    subset_antisymm (Shape.labelSet_one_subset hT hsecs hS hL hζ hcols hcf hadm hadm' hrec htab)
      (Shape.labelSet_one_subset hT hsecs hS hL hζ hcols hcf hadm' hadm hrec htab.symm),
    subset_antisymm (Shape.columnLabels_subset hT hsecs hS hL hζ hcols hcf hrec hadm hadm' htab)
      (Shape.columnLabels_subset hT hsecs hS hL hζ hcols hcf hrec hadm' hadm htab.symm),
    fun θ _ θ' _ hl => ⟨Shape.isFull_of_strictLabel hT hsecs hS hadm hadm' htab hl,
      Shape.isFull_of_strictLabel hT hsecs hS hadm' hadm htab.symm hl.symm⟩⟩

end B0199.Moment.Cube
