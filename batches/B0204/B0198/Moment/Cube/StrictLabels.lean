module

public import B0198.Moment.Cube.Conditions
public import B0198.Moment.Cube.ResidueDivision
public import B0198.Moment.Cube.QuadraticBits

@[expose] public section

noncomputable section

namespace B0198.Moment.Cube

open B0198.Arithmetic B0198.Twists B0198.Moment NumberField

variable {D : Datum}

namespace CubeFrame

variable (fr : CubeFrame D)

theorem representatives_eq_of_agree (hS : IsEnlargedSet D (enlargedSet D))
    (hsec : IsSectionData fr.d (sectionData fr.d))
    (hsep : IsSeparating fr.d (fr.inactive : Set (PrimeIdeal D.F))
      (separatingSet fr.d (fr.inactive : Set (PrimeIdeal D.F))))
    (t : ActiveTuple fr.k D.F) (m : ℕ) (hm : 1 ≤ m) (ht : fr.IsAdmissible t)
    {θ θ' : Gal(D.L/D.F) → Residue D fr.d.lattice m}
    (hθ : θ ∈ representatives fr.d m (fr.twistAt t))
    (hθ' : θ' ∈ representatives fr.d m (fr.twistAt t))
    (hsig : ∀ g ∈ separatingSet fr.d (fr.inactive : Set (PrimeIdeal D.F)), θ g = θ' g)
    (hsel : ∀ q : PrimeIdeal D.F, ((∃ i, q = t.1 i) ∨ q = t.2.1 ∨ q = t.2.2) →
      θ (selTau D.L q) = θ' (selTau D.L q)) : θ = θ' := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hT := lowLattice_stable fr.d
  have key := eq_zero_of_isSeparating hsep (fr.twistAt t) k (fun g => θ g - θ' g)
    (hθ.1.sub hθ'.1) (by
      intro g h
      simp only [hθ.2.1, hθ'.2.1, twistedAction_sub hT]
      abel) (by
      rintro g ⟨q, hqS, hqi, hq, rfl⟩
      by_cases ha : (∃ i, q = t.1 i) ∨ q = t.2.1 ∨ q = t.2.2
      · exact sub_eq_zero.mpr (hsel q ha)
      · simp only [not_or, not_exists] at ha
        have hin := (selTau_spec (L := D.L) q hq).1
        have hχ := fr.quadraticCharacter_twistAt_selTau hS hsec t ht q hq hqS
          (fun h => hqi (Finset.mem_coe.mpr h)) ha.1 ha.2.1 ha.2.2
        have hqD : q ∉ D.S := fun h => hqS (hS.1 h)
        show θ (selTau D.L q) - θ' (selTau D.L q) = 0
        rw [representative_inertia_eq_zero fr.d _ _ hθ q hqD hin hχ,
          representative_inertia_eq_zero fr.d _ _ hθ' q hqD hin hχ, sub_zero]) (by
      intro g hg
      exact sub_eq_zero.mpr (hsig g hg))
  funext g
  exact sub_eq_zero.mp (congrFun key g)

theorem strictLabel_injective (hS : IsEnlargedSet D (enlargedSet D))
    (hsec : IsSectionData fr.d (sectionData fr.d))
    (hsep : IsSeparating fr.d (fr.inactive : Set (PrimeIdeal D.F))
      (separatingSet fr.d (fr.inactive : Set (PrimeIdeal D.F))))
    (t : ActiveTuple fr.k D.F) (m : ℕ) (hm : 1 ≤ m) (ht : fr.IsAdmissible t)
    {θ θ' : Gal(D.L/D.F) → Residue D fr.d.lattice m}
    (hθ : θ ∈ representatives fr.d m (fr.twistAt t))
    (hθ' : θ' ∈ representatives fr.d m (fr.twistAt t))
    (hl : fr.strictLabel m t θ = fr.strictLabel m t θ') : θ = θ' := by
  refine fr.representatives_eq_of_agree hS hsec hsep t m hm ht hθ hθ' (fun g hg =>
    congrFun (congrArg (fun ℓ => ℓ.1) hl) ⟨g, hg⟩) ?_
  rintro q (⟨i, rfl⟩ | rfl | rfl)
  · exact congrFun (congrArg (fun ℓ => ℓ.2.2.1) hl) i
  · exact congrArg (fun ℓ => ℓ.2.2.2.1) hl
  · exact congrArg (fun ℓ => ℓ.2.2.2.2) hl

end CubeFrame

theorem representativesDetermined_of (hS : ∀ D : Datum, IsEnlargedSet D (enlargedSet D))
    (hsec : ∀ (D : Datum) (d : LowDatum D), IsSectionData d (sectionData d))
    (hsep : SeparatingSetSeparates) : RepresentativesDetermined := by
  intro D fr t m hm ht θ hθ θ' hθ' hsig h0 hA hB
  refine fr.representatives_eq_of_agree (hS D) (hsec D fr.d) (hsep D fr.d fr.inactive) t m hm ht
    hθ hθ' hsig ?_
  rintro q (⟨i, rfl⟩ | rfl | rfl)
  · exact h0 i
  · exact hA
  · exact hB

theorem strictLabelInjective_of (h : RepresentativesDetermined) : StrictLabelInjective := by
  intro D fr t m hm ht θ hθ θ' hθ' hl
  exact h D fr t m hm ht θ hθ θ' hθ' (fun g hg =>
    congrFun (congrArg (fun ℓ => ℓ.1) hl) ⟨g, hg⟩)
    (congrFun (congrArg (fun ℓ => ℓ.2.2.1) hl)) (congrArg (fun ℓ => ℓ.2.2.2.1) hl)
    (congrArg (fun ℓ => ℓ.2.2.2.2) hl)

theorem specifiedChoice_of (h : StrictLabelInjective) : SpecifiedChoice := by
  intro D fr spec t hst
  obtain ⟨ht, -, c, hc, hcl, hcol, -⟩ := hst
  refine ⟨c, ⟨hc, hcl, hcol⟩, fun θ hθ => ?_⟩
  exact h D fr t 2 (by norm_num) ht θ hθ.1 c hc (hθ.2.1.trans hcl.symm)

end B0198.Moment.Cube
