module

public import B0199.Moment.Cube.RepresentativeInertia
public import B0199.Moment.Cube.SpecifiedFacts

@[expose] public section

namespace B0199.Moment.Cube

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment

theorem strictLabelInjective_of (hS : ∀ D : Datum, D.S ⊆ enlargedSet D)
    (hsec : ∀ (D : Datum) (d : LowDatum D), IsSectionFamilyP d (fun _ t => t) (sectionScalar d))
    (hsep : SeparatingSetSpec)
    (htame : ∀ (D : Datum) (d : LowDatum D) (q : PrimeIdeal D.F), q ∉ enlargedSet D →
      ∀ w : Gal(D.L/D.F) → Residue D d.lattice 1, IsLocallyConstant w →
      (∀ g h, w (g * h) = w g + residueAct D d.lattice 1 g (w h)) → w (selTau D q) = 0 →
      ∀ g ∈ inertiaAt D q, w g = 0) :
    StrictLabelInjective := by
  intro D d m fr x k hk hadm θ hθ θ' hθ' hl
  obtain ⟨C, hC⟩ := hsep D d
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  exact fr.representatives_eq_of_strictLabel x (hC fr.inactive).1
    (fun i θ hθ q hq hqZ hqx =>
      fr.representatives_vanish_inertia x (hS D) (hsec D d) hadm (i + 1) θ hθ q hq hqZ hqx)
    (fun w hlc hcoc s hs => htame D d (x s) (hadm.1 s).1 w hlc hcoc hs) j θ hθ θ' hθ' hl

theorem specifiedFacts_of (hS : ∀ D : Datum, D.S ⊆ enlargedSet D)
    (hsec : ∀ (D : Datum) (d : LowDatum D), IsSectionFamilyP d (fun _ t => t) (sectionScalar d))
    (hsep : SeparatingSetSpec)
    (htame : ∀ (D : Datum) (d : LowDatum D) (q : PrimeIdeal D.F), q ∉ enlargedSet D →
      ∀ w : Gal(D.L/D.F) → Residue D d.lattice 1, IsLocallyConstant w →
      (∀ g h, w (g * h) = w g + residueAct D d.lattice 1 g (w h)) → w (selTau D q) = 0 →
      ∀ g ∈ inertiaAt D q, w g = 0) :
    SpecifiedFacts :=
  specifiedFacts_of_injective (strictLabelInjective_of hS hsec hsep htame)

end B0199.Moment.Cube
