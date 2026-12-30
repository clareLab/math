module

public import B0194.Groups.ValuationExtension
public import B0194.Groups.IntegralConjugates
public import Mathlib.RingTheory.Valuation.ExtendToLocalization
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.FieldTheory.Normal.Closure
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

@[expose] public noncomputable section

namespace B0194

open Multiplicative IntermediateField

local notation "Δ" => WithZero (Multiplicative ℤ)

def HasFiniteValuationFamily (A : Type*) [CommRing A] : Prop :=
  ∃ (n : ℕ) (v : Fin n → Valuation A Δ),
    ∀ b : Fin n → Δ, {z : A | ∀ i, v i z ≤ b i}.Finite

variable {R A : Type*} [CommRing R] [CommRing A]

theorem HasFiniteValuationFamily.of_injective (h : HasFiniteValuationFamily A)
    (f : R →+* A) (hf : Function.Injective f) : HasFiniteValuationFamily R := by
  obtain ⟨n, v, hv⟩ := h
  exact ⟨n, fun i => (v i).comap f, fun b => (hv b).preimage hf.injOn⟩

variable [IsDomain R] [IsIntegrallyClosed R] [IsDomain A] [Algebra R A] [Module.Finite R A]

omit [IsDomain A] in
theorem finite_valuation_family_of_normal (K L : Type*) [Field K] [Field L]
    [Algebra R K] [IsFractionRing R K] [Algebra K L] [Normal K L] [FiniteDimensional K L]
    [Algebra R L] [IsScalarTower R K L] (φ : A →ₐ[R] L) (hi : Function.Injective φ)
    (v : Valuation K Δ) (hv : ∀ b : Δ, {x : R | v (algebraMap R K x) ≤ b}.Finite) :
    HasFiniteValuationFamily A := by
  classical
  obtain ⟨w, hw⟩ := exists_scaled_valuation_extension v L
  have hf (b : Δ) : {x : R | w (algebraMap R L x) ≤ b}.Finite := by
    refine (hv (max 1 b)).subset ?_
    intro x hx
    change w (algebraMap R L x) ≤ b at hx
    rw [IsScalarTower.algebraMap_apply R K L, hw] at hx
    by_cases h : v (algebraMap R K x) ≤ 1
    · exact le_max_of_le_left h
    exact le_max_of_le_right ((le_self_pow₀ (le_of_not_ge h)
      (Nat.factorial_ne_zero _)).trans hx)
  let e := Fintype.equivFin (L ≃ₐ[K] L)
  refine ⟨_, fun i => w.comap ((e.symm i).toRingEquiv.toRingHom.comp φ.toRingHom), ?_⟩
  intro b
  refine ((finite_integral_conjugates_of_bounds K w hf (b ∘ e)).preimage hi.injOn).subset ?_
  intro x hx
  refine ⟨(IsIntegral.of_finite R x).map φ, fun σ => ?_⟩
  have h : w (e.symm (e σ) (φ x)) ≤ b (e σ) := hx (e σ)
  rwa [e.symm_apply_apply] at h

omit [IsIntegrallyClosed R] in
theorem finite_fraction_extension (K E : Type*) [Field K] [Field E]
    [Algebra R K] [Algebra A E] [IsFractionRing A E]
    [Algebra R E] [Algebra K E] [IsScalarTower R A E] [IsScalarTower R K E]
    [FaithfulSMul R E] : FiniteDimensional K E := by
  obtain ⟨s, hs, he⟩ := Submodule.fg_def.mp (Module.Finite.fg_top (R := R) (M := A))
  have h : (Ideal.span ({1} : Set A) : Set A) ⊆ Submodule.span R s := by
    rw [he]
    exact fun _ _ => Submodule.mem_top
  have ht := IsFractionRing.ideal_span_singleton_map_subset (K := K) R
    (FaithfulSMul.algebraMap_injective R E) h
  rw [map_one, Ideal.span_singleton_one] at ht
  exact ⟨Submodule.fg_def.mpr ⟨_, hs.image (algebraMap A E), top_unique (fun _ _ => ht trivial)⟩⟩

theorem finite_valuation_family_of_finite [FaithfulSMul R A]
    (v : Valuation R Δ) (hn : ∀ x ≠ 0, v x ≠ 0)
    (hv : ∀ b : Δ, {x : R | v x ≤ b}.Finite) :
    HasFiniteValuationFamily A := by
  let K := FractionRing R
  let E := FractionRing A
  let := FractionRing.liftAlgebra R E
  let := FractionRing.isScalarTower_liftAlgebra R E
  have : FiniteDimensional K E := finite_fraction_extension (R := R) (A := A) K E
  let L := normalClosure K E (AlgebraicClosure K)
  let ψ : E →ₐ[K] L := (normalClosure.algHomEquiv K E (AlgebraicClosure K)).symm
    (IsAlgClosed.lift : E →ₐ[K] AlgebraicClosure K)
  let : Algebra R L := ((algebraMap K L).comp (algebraMap R K)).toAlgebra
  have : IsScalarTower R K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let φ := (ψ.restrictScalars R).comp (IsScalarTower.toAlgHom R A E)
  have he : nonZeroDivisors R ≤ v.supp.primeCompl := fun x hx =>
    hn x (nonZeroDivisors.ne_zero hx)
  apply finite_valuation_family_of_normal K L φ
    (ψ.injective.comp (IsFractionRing.injective A E)) (v.extendToLocalization he K)
  intro b
  simpa only [Valuation.extendToLocalization_apply_map_apply] using hv b

end B0194
