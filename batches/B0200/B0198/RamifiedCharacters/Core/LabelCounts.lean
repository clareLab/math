module

public import B0198.RamifiedCharacters.Core.FrobeniusEquations

@[expose] public section

noncomputable section

namespace B0198.Moment

open B0198.Arithmetic B0198.Twists NumberField B0198.RamifiedCharacters

variable {D : Datum}

def labelSet (d : LowDatum D) (X : ℕ) (a : SquareClass D.F)
    (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2) :
    Set (oddSupportFinset D a → Residue D d.lattice 1 × ZMod 2) :=
  {m | (∀ p, (m p).2 = 1) ∧
    (∀ p, d.column (selPhi D.L p.1) =
      residueAction D d.lattice 1 (selPhi D.L p.1) (m p).1 - (m p).1) ∧
    (∀ p, FrobeniusCondition d p.1 (m p).1
      (zS (selPhi D.L p.1) + ∑ q, sectionExtended d q.1 (m q) (selPhi D.L p.1))) ∧
    AddSubgroup.closure {x | ∃ p, p.1 ∈ largePrimes D X a ∧ ∃ g : Gal(D.L/D.F),
      x = extendedAction d g (m p)} = ⊤}

theorem mem_labelSet (hS : IsEnlargedSet D (enlargedSet D))
    {d : LowDatum D} (hd : HasReferencePair d) {X : ℕ} {a : SquareClass D.F}
    {θ : Gal(D.L/D.F) → Residue D d.lattice 2} (hθ : θ ∈ representatives d 2 a)
    (hcol : ∀ g, residueMap D d.lattice 2 1 (θ g) = d.column g) (hfull : IsFull d 2 X a θ) :
    (fun p : oddSupportFinset D a => extendedCocycle d a θ (selTau D.L p.1)) ∈
      labelSet d X a (unramifiedComponent d a θ) := by
  have hP : ∀ p : oddSupportFinset D a, p.1 ∉ enlargedSet D ∧
      ¬ Even (ord p.1 (Quotient.out a)) := fun p => mem_oddSupportFinset.1 p.2
  refine ⟨fun p => ?_, fun p => (frobenius_equations hS hd hθ hcol (hP p).1 (hP p).2).1,
    fun p => ?_, ?_⟩
  · dsimp only
    rw [extendedCocycle_selTau hS hd hcol (hP p).1 (hP p).2]
  · have h := (frobenius_equations hS hd hθ hcol (hP p).1 (hP p).2).2
    rw [extendedCocycle_eq_add d a θ (selPhi D.L p.1)] at h
    dsimp only
    rw [Finset.sum_coe_sort (oddSupportFinset D a)
      (fun q => sectionExtended d q (extendedCocycle d a θ (selTau D.L q)) (selPhi D.L p.1))]
    exact h
  · rw [isFull_iff_extendedCocycle hS hd hcol] at hfull
    rw [← hfull]
    congr 1
    ext x
    constructor
    · rintro ⟨p, hp, g, rfl⟩
      exact ⟨p.1, hp, g, rfl⟩
    · rintro ⟨p, hp, g, rfl⟩
      exact ⟨⟨p, mem_oddSupportFinset.2 hp.1⟩, hp, g, rfl⟩

theorem fullCount_le_sum_labelSet (hS : IsEnlargedSet D (enlargedSet D))
    (hsec : Local.SectionFamilies) {d : LowDatum D} (hd : HasReferencePair d) (X : ℕ)
    (a : SquareClass D.F) :
    fullCount d X a ≤
      ∑ zS ∈ (finite_unramifiedCocycles hS d).toFinset, (labelSet d X a zS).ncard := by
  classical
  have hT := lattice_stable d
  have : Finite (Residue D d.lattice 1) := residue_finite hT
  let f : (Gal(D.L/D.F) → Residue D d.lattice 2) →
      (Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2) ×
        (oddSupportFinset D a → Residue D d.lattice 1 × ZMod 2) :=
    fun θ => (unramifiedComponent d a θ, fun p => extendedCocycle d a θ (selTau D.L p.1))
  let C : (Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2) →
      Finset (oddSupportFinset D a → Residue D d.lattice 1 × ZMod 2) :=
    fun zS => (Set.toFinite (labelSet d X a zS)).toFinset
  let t := (finite_unramifiedCocycles hS d).toFinset.biUnion fun zS => (C zS).image (Prod.mk zS)
  calc fullCount d X a ≤ t.card := by
        rw [← Set.ncard_coe_finset]
        unfold fullCount
        refine Set.ncard_le_ncard_of_injOn f ?_ ?_
        · rintro θ ⟨hθ, hcol, hfull⟩
          rw [Finset.mem_coe, Finset.mem_biUnion]
          refine ⟨unramifiedComponent d a θ, (finite_unramifiedCocycles hS d).mem_toFinset.2
            (isUnramifiedCocycle_unramifiedComponent hS hsec hd hθ hcol),
            Finset.mem_image.2 ⟨_, (Set.toFinite _).mem_toFinset.2
              (mem_labelSet hS hd hθ hcol hfull), rfl⟩⟩
        · rintro θ ⟨-, hcol, -⟩ θ' ⟨-, hcol', -⟩ e
          apply extendedCocycle_injOn hd a hcol hcol'
          have e₁ : unramifiedComponent d a θ = unramifiedComponent d a θ' :=
            congrArg Prod.fst e
          have e₂ : (fun p : oddSupportFinset D a => extendedCocycle d a θ (selTau D.L p.1)) =
              fun p => extendedCocycle d a θ' (selTau D.L p.1) := congrArg Prod.snd e
          funext g
          rw [extendedCocycle_eq_add d a θ g, extendedCocycle_eq_add d a θ' g, e₁]
          congr 1
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [congrFun e₂ ⟨p, hp⟩]
    _ ≤ ∑ zS ∈ (finite_unramifiedCocycles hS d).toFinset, (C zS).card := by
        exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun zS _ => Finset.card_image_le)
    _ = ∑ zS ∈ (finite_unramifiedCocycles hS d).toFinset, (labelSet d X a zS).ncard :=
        Finset.sum_congr rfl fun zS _ => (Set.ncard_eq_toFinset_card _ _).symm

end B0198.Moment
