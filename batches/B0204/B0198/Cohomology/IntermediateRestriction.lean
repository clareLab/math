module

public import B0198.Cohomology.RestrictionEquivalence
public import B0198.Cohomology.FixedCoordinates
import Mathlib.FieldTheory.Galois.Profinite

public section

namespace B0198.Cohomology

open IntermediateField

variable {K : Type} [Field K] [CharZero K]

theorem intermediateRestriction : Statements.IntermediateRestriction := by
  intro K _ _ E c hc H
  have : IsAlgClosure E (AlgebraicClosure K) :=
    ⟨inferInstance, (IsAlgClosure.isAlgebraic (R := K)).extendScalars
      (algebraMap K E).injective⟩
  let e := IsAlgClosure.equiv E (AlgebraicClosure K) (AlgebraicClosure E)
  have he : ExtendsEmbedding (algebraMap K E) e.toRingEquiv.toRingHom :=
    fun x => e.commutes (algebraMap K E x)
  obtain ⟨r, hr, _⟩ := fieldLocalization K E _ _ he
  have act (g : Gal(AlgebraicClosure E/E)) (x : AlgebraicClosure K) :
      e ((show Gal(AlgebraicClosure K/K) from r.res g) x) = g (e x) := hr.1 g x
  have mem (g : (absoluteUnits E).G) : r.res g ∈ H := by
    let σ : Gal(AlgebraicClosure E/E) := g
    let τ : Gal(AlgebraicClosure K/K) := r.res g
    change τ ∈ E.fixingSubgroup
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    apply e.injective
    refine (act σ x).trans ?_
    have h : e x = algebraMap E (AlgebraicClosure E) ⟨x, hx⟩ := e.commutes ⟨x, hx⟩
    rw [h, σ.commutes]
  have inj : Function.Injective r.res := by
    intro g l h
    apply AlgEquiv.ext
    intro x
    obtain ⟨y, rfl⟩ := e.surjective x
    exact (act g y).symm.trans ((congrArg (fun σ : Gal(AlgebraicClosure K/K) =>
      e (σ y)) h).trans (act l y))
  have surj (g : (absoluteUnits K).G) (hg : g ∈ H) : ∃ t, r.res t = g := by
    let σ : Gal(AlgebraicClosure K/K) := g
    have hσ : σ ∈ E.fixingSubgroup := hg
    rw [IntermediateField.mem_fixingSubgroup_iff] at hσ
    let τ : Gal(AlgebraicClosure K/E) := {
      toRingEquiv := σ.toRingEquiv
      commutes' := fun x => hσ x.val x.property }
    let t := (e.symm.trans τ).trans e
    refine ⟨t, ?_⟩
    apply AlgEquiv.ext
    intro x
    apply e.injective
    refine (act t x).trans ?_
    change e (τ (e.symm (e x))) = e (σ x)
    rw [e.symm_apply_apply]
    rfl
  have iso : Function.Bijective r.incl := by
    let j := (Units.map e.toRingEquiv.toRingHom.toMonoidHom).toAdditive
    let k := (Units.map e.symm.toRingEquiv.toRingHom.toMonoidHom).toAdditive
    have hj (x : (absoluteUnits K).A) : r.incl x = j x := unitValue_injective (hr.2 x)
    constructor
    · intro x y h
      rw [hj, hj] at h
      exact unitValue_injective (e.injective (congrArg
        (unitValue (K := E) (L := AlgebraicClosure E)) h))
    · intro y
      refine ⟨k y, ?_⟩
      apply unitValue_injective
      exact (hr.2 (k y)).trans (e.apply_symm_apply (unitValue (K := E)
        (L := AlgebraicClosure E) y))
  have : CompactSpace (absoluteUnits E).G :=
    inferInstanceAs (CompactSpace Gal(AlgebraicClosure E/E))
  have : T2Space (absoluteUnits K).G := krullTopology_t2 (K := K) (L := AlgebraicClosure K)
  rw [← r.splits_iff H mem inj surj iso c]
  exact ⟨fun h => embeddingIndependence K E _ c hc h _ r he hr, fun h => ⟨_, r, he, hr, h⟩⟩

end B0198.Cohomology
