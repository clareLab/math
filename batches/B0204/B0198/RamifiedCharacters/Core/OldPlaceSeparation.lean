module

public import B0198.RamifiedCharacters.Core.PairRectangle
public import B0198.RamifiedCharacters.Core.DecompositionSeparation
public import B0198.RamifiedCharacters.Core.InfiniteDecomposition
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import Mathlib.Algebra.Module.Hom
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

@[expose] public section

noncomputable section

namespace B0198.Moment

open B0198.Arithmetic B0198.Twists NumberField B0198.RamifiedCharacters

section Generic

variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]

theorem exists_oldPlace_separation (K : IntermediateField F L) [FiniteDimensional F K]
    [IsGalois F K] (S : Finset (PrimeIdeal F)) {Ξ : Type} [AddCommGroup Ξ] [Module (ZMod 2) Ξ]
    [Finite Ξ] (act : Gal(L/F) → Ξ →+ Ξ) (hact : ∀ g ∈ K.fixingSubgroup, ∀ x, act g x = x) :
    ∃ (C : Type) (_ : Finite C) (κ : (Gal(L/F) → Ξ) → C), ∀ Y Y' : Gal(L/F) → Ξ,
      IsLocallyConstant Y → (∀ g h, Y (g * h) = Y g + act g (Y h)) →
      IsLocallyConstant Y' → (∀ g h, Y' (g * h) = Y' g + act g (Y' h)) →
      κ Y = κ Y' → ∀ v : Place F, IsOld S v → ∀ g ∈ decomposition L v, Y g = Y' g := by
  classical
  have : NumberField K := NumberField.of_module_finite F K
  have hw : ∀ p : PrimeIdeal F, (primeAbove L p).under (𝓞 K) ≠ ⊥ := fun p => by
    have := (primeAbove_spec (L := L) p).2
    exact Ideal.ne_bot_of_liesOver_of_ne_bot p.ne_bot _
  have key := fun p : S => exists_decomposition_separation K (primeAbove L p.1)
    (primeAbove_spec (L := L) p.1).1 (hw p.1) act hact
  choose κf hκf using key
  let T : S → Type := fun p => (Gal(K/F) → Ξ) × ((Ξ →+ ZMod 2) →
    𝓞 K ⧸ ((primeAbove L p.1).under (𝓞 K)) ^ (2 * Module.finrank ℚ K + 2))
  have hT : ∀ p, Finite (T p) := fun p => by
    have : Finite (Ξ →+ ZMod 2) := finite_addMonoidHom
    have h0 : ((primeAbove L p.1).under (𝓞 K)) ^ (2 * Module.finrank ℚ K + 2) ≠ ⊥ :=
      pow_ne_zero _ (hw p.1)
    have := Ring.HasFiniteQuotients.finiteQuotient h0
    infer_instance
  have hD : ∀ w : InfinitePlace F, Finite (decomposition L (.inr w)) :=
    fun w => (finite_decomposition_infinite (L := L) w).1
  let IsCoc : (Gal(L/F) → Ξ) → Prop := fun Y =>
    IsLocallyConstant Y ∧ ∀ g h, Y (g * h) = Y g + act g (Y h)
  let κ : (Gal(L/F) → Ξ) → ((p : S) → Option (T p)) ×
      ((w : InfinitePlace F) → decomposition L (.inr w) → Ξ) := fun Y =>
    (fun p => if h : IsCoc Y then some (κf p ⟨Y, h⟩) else none, fun w g => Y g.1)
  refine ⟨_, inferInstance, κ, fun Y Y' hY hYc hY' hYc' hκ v hv g hg => ?_⟩
  obtain ⟨h1, h2⟩ := Prod.mk.inj hκ
  rcases v with p | w
  · have hp : p ∈ S := hv
    have e := congrFun h1 ⟨p, hp⟩
    have hc : IsCoc Y := ⟨hY, hYc⟩
    have hc' : IsCoc Y' := ⟨hY', hYc'⟩
    simp only [dite_eq_left hc, dite_eq_left hc', Option.some.injEq] at e
    exact hκf ⟨p, hp⟩ ⟨Y, hc⟩ ⟨Y', hc'⟩ e g hg
  · exact congrFun (congrFun h2 w) ⟨g, hg⟩

end Generic

variable {D : Datum}

def extendedDualActionHom (d : LowDatum D) (g : Gal(D.L/D.F)) :
    (Residue D d.lattice 1 × ZMod 2 →+ ZMod 2) →+ (Residue D d.lattice 1 × ZMod 2 →+ ZMod 2) where
  toFun := extendedDualAction d g
  map_zero' := AddMonoidHom.ext fun m => by
    rw [extendedDualAction_eq]
    rfl
  map_add' l l' := AddMonoidHom.ext fun m => by
    rw [extendedDualAction_eq, AddMonoidHom.add_apply, AddMonoidHom.add_apply,
      extendedDualAction_eq, extendedDualAction_eq]

theorem exists_dualSection_separation (hsec : Local.SectionFamilies) (d : LowDatum D)
    (l : Residue D d.lattice 1 × ZMod 2 →+ ZMod 2) :
    ∃ (C : Type) (_ : Finite C) (κ : PrimeIdeal D.F → C), ∀ p p' : PrimeIdeal D.F,
      ((2 : 𝓞 D.F) ∉ p.asIdeal ∧ p ∉ enlargedSet D) →
      ((2 : 𝓞 D.F) ∉ p'.asIdeal ∧ p' ∉ enlargedSet D) →
      extendedDualAction d (selPhi D.L p) l = l → extendedDualAction d (selPhi D.L p') l = l →
      κ p = κ p' → ∀ w : Place D.F, IsOld (enlargedSet D) w →
        ∃ x : Residue D d.lattice 1 × ZMod 2 →+ ZMod 2, ∀ g ∈ decomposition D.L w,
          sectionExtendedDual d p l g - sectionExtendedDual d p' l g =
            extendedDualAction d g x - x := by
  have hT := lattice_stable d
  have : FiniteDimensional D.F (residualField D d.lattice) := finiteDimensional_residualField hT
  have : IsGalois D.F (residualField D d.lattice) := isGalois_residualField hT
  have : Finite (Residue D d.lattice 1 × ZMod 2 →+ ZMod 2) := finite_addMonoidHom
  have hR : IsSectionData d (sectionData d) := Classical.epsilon_spec (hsec D d)
  have hact : ∀ g ∈ (residualField D d.lattice).fixingSubgroup, ∀ x,
      extendedDualActionHom d g x = x := fun g hg x =>
    dual_trivial (extendedAction d) (extendedDualAction d)
      (fun g l m => extendedDualAction_eq d g l m) _ (fun g hg m => extendedAction_trivial d hg m)
      g hg x
  obtain ⟨C, hC, κ, hκ⟩ := exists_oldPlace_separation (residualField D d.lattice) (enlargedSet D)
    (extendedDualActionHom d) hact
  refine ⟨C, hC, fun p => κ (sectionExtendedDual d p l), ?_⟩
  intro p p' hp hp' hl hl' e w hw
  obtain ⟨h1, h2, -, -⟩ := hR.2.2.2.1 p hp.1 hp.2 l hl
  obtain ⟨h1', h2', -, -⟩ := hR.2.2.2.1 p' hp'.1 hp'.2 l hl'
  refine ⟨0, fun g hg => ?_⟩
  rw [show sectionExtendedDual d p l g = sectionExtendedDual d p' l g from
    hκ _ _ h1 h2 h1' h2' e w hw g hg, sub_self]
  exact (sub_eq_zero.2 ((extendedDualActionHom d g).map_zero)).symm

theorem exists_section_separation (hsec : Local.SectionFamilies) (d : LowDatum D)
    (m : Residue D d.lattice 1 × ZMod 2) :
    ∃ (C : Type) (_ : Finite C) (κ : PrimeIdeal D.F → C), ∀ q q' : PrimeIdeal D.F,
      ((2 : 𝓞 D.F) ∉ q.asIdeal ∧ q ∉ enlargedSet D) →
      ((2 : 𝓞 D.F) ∉ q'.asIdeal ∧ q' ∉ enlargedSet D) →
      extendedAction d (selPhi D.L q) m = m → extendedAction d (selPhi D.L q') m = m →
      κ q = κ q' → ∀ w : Place D.F, IsOld (enlargedSet D) w →
        ∃ x : Residue D d.lattice 1 × ZMod 2, ∀ g ∈ decomposition D.L w,
          sectionExtended d q m g - sectionExtended d q' m g = extendedAction d g x - x := by
  have hT := lattice_stable d
  have : FiniteDimensional D.F (residualField D d.lattice) := finiteDimensional_residualField hT
  have : IsGalois D.F (residualField D d.lattice) := isGalois_residualField hT
  have hR : IsSectionData d (sectionData d) := Classical.epsilon_spec (hsec D d)
  obtain ⟨C, hC, κ, hκ⟩ := exists_oldPlace_separation (residualField D d.lattice) (enlargedSet D)
    (extendedActionHom d) (fun g hg x => extendedAction_trivial d hg x)
  refine ⟨C, hC, fun q => κ (sectionExtended d q m), ?_⟩
  intro q q' hq hq' hm hm' e w hw
  obtain ⟨h1, h2, -, -⟩ := hR.2.2.1 q hq.1 hq.2 m hm
  obtain ⟨h1', h2', -, -⟩ := hR.2.2.1 q' hq'.1 hq'.2 m hm'
  refine ⟨0, fun g hg => ?_⟩
  rw [show sectionExtended d q m g = sectionExtended d q' m g from
    hκ _ _ h1 h2 h1' h2' e w hw g hg, sub_self]
  exact (sub_eq_zero.2 ((extendedAction_laws d).2.2.1 g)).symm

end B0198.Moment
