module

public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import B0134.Linear.Idempotents

@[expose] public section

namespace B0134

open Module B0038

universe u

noncomputable section

variable {K : Type u} [Field K] {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {A : Type*} [CommRing A] [Algebra K A] [IsArtinianRing A] [IsReduced A]
  [DecidableEq (MaximalSpectrum A)]

def blockIdempotent (𝔪 : MaximalSpectrum A) : A :=
  (IsArtinianRing.equivPi A).symm (Pi.single 𝔪 1)

variable [Fintype (MaximalSpectrum A)]

theorem completeOrthogonalIdempotents_blockIdempotent :
    CompleteOrthogonalIdempotents (blockIdempotent (A := A)) :=
  (CompleteOrthogonalIdempotents.single fun 𝔪 : MaximalSpectrum A => A ⧸ 𝔪.asIdeal).map
    ((IsArtinianRing.equivPi A).symm : (∀ 𝔪 : MaximalSpectrum A, A ⧸ 𝔪.asIdeal) →+* A)

omit [Fintype (MaximalSpectrum A)] in
theorem mul_blockIdempotent_eq_zero {a : A} {𝔪 : MaximalSpectrum A} (ha : a ∈ 𝔪.asIdeal) :
    a * blockIdempotent 𝔪 = 0 := by
  apply (IsArtinianRing.equivPi A).injective
  rw [map_mul, blockIdempotent, AlgEquiv.apply_symm_apply, map_zero]
  funext 𝔫
  rw [Pi.mul_apply, IsArtinianRing.equivPi_apply, Pi.zero_apply]
  by_cases h : 𝔫 = 𝔪
  · subst h
    rw [Ideal.Quotient.eq_zero_iff_mem.2 ha, zero_mul]
  · rw [Pi.single_eq_of_ne h, mul_zero]

variable (ψ : A →ₐ[K] Module.End K V)

def blockProjection (𝔪 : MaximalSpectrum A) : Module.End K V := ψ (blockIdempotent 𝔪)

omit [FiniteDimensional K V] in
theorem completeOrthogonalIdempotents_blockProjection :
    CompleteOrthogonalIdempotents (blockProjection ψ) :=
  completeOrthogonalIdempotents_blockIdempotent.map ψ.toRingHom

omit [Fintype (MaximalSpectrum A)] [FiniteDimensional K V] in
theorem commute_blockProjection (a : A) (𝔪 : MaximalSpectrum A) :
    ψ a * blockProjection ψ 𝔪 = blockProjection ψ 𝔪 * ψ a := by
  rw [blockProjection, ← map_mul, ← map_mul, mul_comm]

omit [Fintype (MaximalSpectrum A)] [FiniteDimensional K V] in
theorem commute_blockProjection_of_commute (X : Module.End K V) (hX : ∀ a, X * ψ a = ψ a * X)
    (𝔪 : MaximalSpectrum A) : X * blockProjection ψ 𝔪 = blockProjection ψ 𝔪 * X :=
  hX _

def blockAction (𝔪 : MaximalSpectrum A) :
    A →ₐ[K] Module.End K ↥(LinearMap.range (blockProjection ψ 𝔪)) where
  toFun a := blockRestrict (blockProjection ψ) (ψ a) (commute_blockProjection ψ a) 𝔪
  map_one' := LinearMap.ext fun v => Subtype.ext (by simp [blockRestrict_apply])
  map_mul' a b := LinearMap.ext fun v => Subtype.ext (by simp [blockRestrict_apply])
  map_zero' := LinearMap.ext fun v => Subtype.ext (by simp [blockRestrict_apply])
  map_add' a b := LinearMap.ext fun v => Subtype.ext (by simp [blockRestrict_apply])
  commutes' c := LinearMap.ext fun v => Subtype.ext (by
    simp [blockRestrict_apply, AlgHom.commutes, Module.algebraMap_end_apply])

omit [Fintype (MaximalSpectrum A)] [FiniteDimensional K V] in
theorem blockAction_apply (𝔪 : MaximalSpectrum A) (a : A)
    (v : ↥(LinearMap.range (blockProjection ψ 𝔪))) : (blockAction ψ 𝔪 a v : V) = ψ a v := rfl

def residueAction (𝔪 : MaximalSpectrum A) :
    (A ⧸ 𝔪.asIdeal) →ₐ[K] Module.End K ↥(LinearMap.range (blockProjection ψ 𝔪)) :=
  Ideal.Quotient.liftₐ 𝔪.asIdeal (blockAction ψ 𝔪) fun a ha => by
    refine LinearMap.ext fun v => Subtype.ext ?_
    obtain ⟨u, hu⟩ := v.2
    rw [blockAction_apply, LinearMap.zero_apply, Submodule.coe_zero, ← hu, blockProjection,
      ← mul_apply_eq_comp, ← map_mul, mul_blockIdempotent_eq_zero ha, map_zero,
      LinearMap.zero_apply]

omit [Fintype (MaximalSpectrum A)] [FiniteDimensional K V] in
theorem residueAction_mk (𝔪 : MaximalSpectrum A) (a : A) :
    residueAction ψ 𝔪 (Ideal.Quotient.mk 𝔪.asIdeal a) = blockAction ψ 𝔪 a := by
  rw [residueAction, Ideal.Quotient.liftₐ_apply]
  exact Ideal.Quotient.lift_mk _ _ _

omit [Fintype (MaximalSpectrum A)] [FiniteDimensional K V] in
theorem blockRestrict_commute_residueAction (X : Module.End K V)
    (hX : ∀ a, X * ψ a = ψ a * X) (𝔪 : MaximalSpectrum A) (l : A ⧸ 𝔪.asIdeal) :
    blockRestrict (blockProjection ψ) X (commute_blockProjection_of_commute ψ X hX) 𝔪 *
        residueAction ψ 𝔪 l =
      residueAction ψ 𝔪 l *
        blockRestrict (blockProjection ψ) X (commute_blockProjection_of_commute ψ X hX) 𝔪 := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective l
  rw [residueAction_mk]
  refine LinearMap.ext fun v => Subtype.ext ?_
  simp only [mul_apply_eq_comp, blockRestrict_apply, blockAction_apply]
  rw [← mul_apply_eq_comp, hX a, mul_apply_eq_comp]

omit [FiniteDimensional K V] in
theorem blockSum_commute_of_residueAction
    (B : ∀ 𝔪, Module.End K ↥(LinearMap.range (blockProjection ψ 𝔪)))
    (hB : ∀ 𝔪 l, B 𝔪 * residueAction ψ 𝔪 l = residueAction ψ 𝔪 l * B 𝔪) (a : A) :
    blockSum (blockProjection ψ) B * ψ a = ψ a * blockSum (blockProjection ψ) B := by
  refine blockSum_commute (completeOrthogonalIdempotents_blockProjection ψ) B (ψ a)
    (commute_blockProjection ψ a) fun 𝔪 => ?_
  have h := hB 𝔪 (Ideal.Quotient.mk 𝔪.asIdeal a)
  rw [residueAction_mk] at h
  exact h

end

end B0134
