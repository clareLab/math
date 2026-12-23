module

public import Mathlib.Algebra.AffineMonoid.UniqueSums
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Mathlib.RingTheory.Polynomial.IsIntegral
public import Mathlib.RingTheory.RamificationInertia.Ramification
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.Spectrum.Prime.Noetherian
public import Mathlib.RingTheory.TotallySplit

@[expose] public section

open Polynomial

namespace B0078

noncomputable section

namespace OrbitClosure

attribute [local instance] FractionRing.liftAlgebra

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem exists_dvr {D : Type} [CommRing D] [IsDomain D] [Algebra ℂ D]
    (ι : ℂ[X] →ₐ[ℂ] D) (hι : Function.Injective ι) (hfin : ι.toRingHom.Finite)
    (ev : D →ₐ[ℂ] ℂ) (hne : RingHom.ker ev ≠ ⊥) :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : IsDiscreteValuationRing R)
      (_ : Algebra ℂ R) (res : R →+* ℂ), (∀ c, res (algebraMap ℂ R c) = c) ∧
      (∀ r, res r = 0 ↔ r ∈ IsLocalRing.maximalIdeal R) ∧
      ∃ ρ : D →+* R, Function.Injective ρ ∧ (∀ c, ρ (algebraMap ℂ D c) = algebraMap ℂ R c) ∧
        ∀ x, res (ρ x) = ev x := by
  classical
  let : Algebra ℂ[X] D := ι.toRingHom.toAlgebra
  have hιa : ∀ p, algebraMap ℂ[X] D p = ι p := fun _ => rfl
  have : Module.Finite ℂ[X] D := hfin
  have : Module.IsTorsionFree ℂ[X] D := (Module.isTorsionFree_iff_algebraMap_injective).mpr hι
  have hinjD : Function.Injective (algebraMap D (FractionRing D)) :=
    IsFractionRing.injective D (FractionRing D)
  have : Module.IsTorsionFree ℂ[X] (FractionRing D) := by
    rw [Module.isTorsionFree_iff_algebraMap_injective,
      IsScalarTower.algebraMap_eq ℂ[X] D (FractionRing D)]
    exact hinjD.comp hι
  have : FiniteDimensional (FractionRing ℂ[X]) (FractionRing D) := inferInstance
  have : CharZero (FractionRing ℂ[X]) :=
    charZero_of_injective_algebraMap (algebraMap ℂ (FractionRing ℂ[X])).injective
  have : Algebra.IsSeparable (FractionRing ℂ[X]) (FractionRing D) := inferInstance
  set D'' := integralClosure ℂ[X] (FractionRing D)
  have : IsDedekindDomain D'' :=
    integralClosure.isDedekindDomain ℂ[X] (FractionRing ℂ[X]) (FractionRing D)
  have hintD : ∀ x : D, algebraMap D (FractionRing D) x ∈ D'' := fun x => by
    rw [mem_integralClosure_iff]
    exact (Algebra.IsIntegral.isIntegral (R := ℂ[X]) x).map
      (IsScalarTower.toAlgHom ℂ[X] D (FractionRing D))
  let ρ₀ : D →+* D'' := (algebraMap D (FractionRing D)).codRestrict D'' hintD
  have hρ₀ : Function.Injective ρ₀ := fun a b h => hinjD (congrArg Subtype.val h)
  let : Algebra D D'' := ρ₀.toAlgebra
  have : IsScalarTower ℂ[X] D D'' := IsScalarTower.of_algebraMap_eq fun p => Subtype.ext
    (IsScalarTower.algebraMap_apply ℂ[X] D (FractionRing D) p)
  have : Algebra.IsIntegral D D'' := ⟨fun x => (integralClosure.isIntegral x).tower_top⟩
  have hevs : Function.Surjective ev := fun c => ⟨algebraMap ℂ D c, ev.commutes c⟩
  set 𝔪 := RingHom.ker ev
  have h𝔪 : 𝔪.IsMaximal := RingHom.ker_isMaximal_of_surjective ev hevs
  have hker : RingHom.ker (algebraMap D D'') ≤ 𝔪 := by
    rw [(RingHom.injective_iff_ker_eq_bot (algebraMap D D'')).mp hρ₀]; exact bot_le
  obtain ⟨𝔑, h𝔑max, h𝔑⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := D'') 𝔪 hker
  have h𝔑0 : 𝔑 ≠ ⊥ := by
    rintro rfl
    apply hne
    rw [← h𝔑, Ideal.under, Ideal.comap_bot_of_injective (algebraMap D D'') hρ₀]
  have := h𝔑max
  set R := Localization.AtPrime 𝔑
  have : IsDiscreteValuationRing R :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain D'' h𝔑0 R
  have hinjR : Function.Injective (algebraMap D'' R) :=
    IsLocalization.injective R (Ideal.primeCompl_le_nonZeroDivisors 𝔑)
  let ρ : D →+* R := (algebraMap D'' R).comp ρ₀
  have hρ : Function.Injective ρ := hinjR.comp hρ₀
  let : Algebra ℂ R := (ρ.comp (algebraMap ℂ D)).toAlgebra
  let φ : ℂ →+* IsLocalRing.ResidueField R := (IsLocalRing.residue R).comp (algebraMap ℂ R)
  have hρ₀C : ∀ c : ℂ, ρ₀ (algebraMap ℂ D c) = algebraMap ℂ[X] D'' (Polynomial.C c) := by
    intro c
    rw [← ι.commutes c, ← hιa]
    exact (IsScalarTower.algebraMap_apply ℂ[X] D D'' _).symm
  have hφeq : φ = ((IsLocalRing.residue R).comp (algebraMap D'' R)).comp
      ((algebraMap ℂ[X] D'').comp Polynomial.C) := RingHom.ext fun c => by
    show IsLocalRing.residue R (algebraMap D'' R (ρ₀ (algebraMap ℂ D c))) = _
    rw [hρ₀C]; rfl
  have aux : ∀ (A : Type) [CommRing A] (a s t i m : A), s * m = a → t * s + i = 1 →
      a * t - m = -(m * i) := by
    intro A _ a s t i m h1 h2
    linear_combination m * h2 - t * h1
  have hsurjres : Function.Surjective ((IsLocalRing.residue R).comp (algebraMap D'' R)) := by
    intro z
    obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective z
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective 𝔑.primeCompl r
    obtain ⟨t, i, hi, hti⟩ := h𝔑max.exists_inv s.2
    refine ⟨a * t, ?_⟩
    simp only [RingHom.comp_apply]
    have h1 : algebraMap D'' R (s : D'') * IsLocalization.mk' R a s = algebraMap D'' R a :=
      IsLocalization.mk'_spec' R a s
    have h2 : algebraMap D'' R t * algebraMap D'' R (s : D'') + algebraMap D'' R i = 1 := by
      rw [← map_mul, ← map_add, hti, map_one]
    have e := aux R _ _ _ _ _ h1 h2
    have hi' : IsLocalRing.residue R (algebraMap D'' R i) = 0 :=
      (IsLocalRing.residue_eq_zero_iff (R := R) _).mpr
        ((IsLocalization.AtPrime.to_map_mem_maximal_iff R 𝔑 i).mpr hi)
    have := congrArg (IsLocalRing.residue R) e
    simp only [map_sub, map_neg, map_mul, hi', mul_zero, neg_zero, sub_eq_zero] at this
    simp only [map_mul]
    exact this
  have hft : φ.FiniteType := by
    rw [hφeq]
    refine RingHom.FiniteType.comp_surjective (RingHom.FiniteType.comp ?_ ?_) hsurjres
    · have := IsIntegralClosure.finite ℂ[X] (FractionRing ℂ[X]) (FractionRing D) D''
      exact (RingHom.finite_algebraMap.mpr inferInstance).finiteType
    · exact RingHom.finiteType_algebraMap.mpr inferInstance
  have hφalg : algebraMap ℂ (IsLocalRing.ResidueField R) = φ := RingHom.ext fun c => rfl
  have hft' : (algebraMap ℂ (IsLocalRing.ResidueField R)).FiniteType := by rw [hφalg]; exact hft
  have : Algebra.FiniteType ℂ (IsLocalRing.ResidueField R) := RingHom.finiteType_algebraMap.mp hft'
  have : Module.Finite ℂ (IsLocalRing.ResidueField R) :=
    finite_of_finite_type_of_isJacobsonRing ℂ _
  have : Algebra.IsIntegral ℂ (IsLocalRing.ResidueField R) := Algebra.IsIntegral.of_finite ℂ _
  have hφs : Function.Surjective φ := by
    rw [← hφalg]; exact IsAlgClosed.algebraMap_bijective_of_isIntegral.2
  let e := RingEquiv.ofBijective φ ⟨φ.injective, hφs⟩
  let res : R →+* ℂ := (e.symm : IsLocalRing.ResidueField R →+* ℂ).comp (IsLocalRing.residue R)
  have hres : ∀ c, res (algebraMap ℂ R c) = c := fun c =>
    e.symm_apply_apply c
  refine ⟨R, inferInstance, inferInstance, inferInstance, inferInstance, res, hres, ?_, ρ, hρ,
    fun c => rfl, ?_⟩
  · intro r
    show e.symm (IsLocalRing.residue R r) = 0 ↔ _
    rw [map_eq_zero_iff _ e.symm.injective]
    exact IsLocalRing.residue_eq_zero_iff (R := R) r
  · intro x
    have hx : x - algebraMap ℂ D (ev x) ∈ 𝔪 := by
      rw [RingHom.mem_ker, map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply,
        sub_self]
    rw [← h𝔑] at hx
    have hx' : algebraMap D'' R (ρ₀ (x - algebraMap ℂ D (ev x))) ∈ IsLocalRing.maximalIdeal R :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff R 𝔑 _).mpr hx
    have hx'' := (IsLocalRing.residue_eq_zero_iff (R := R) _).mpr hx'
    rw [map_sub, map_sub, map_sub, sub_eq_zero] at hx''
    have : res (ρ x) = res (algebraMap ℂ R (ev x)) := by
      show e.symm (IsLocalRing.residue R (ρ x)) = e.symm (IsLocalRing.residue R (algebraMap ℂ R (ev
          x)))
      exact congrArg e.symm hx''
    rw [this, hres]

end OrbitClosure

end

end B0078
