module

public import B0200.Discriminant.Coordinates
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.FieldTheory.Minpoly.Finite
public import Mathlib.Algebra.Polynomial.Derivative

public section

namespace B0200

open NumberField Polynomial

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

theorem natDegree_minpoly_field (h2 : Module.finrank F K = 2) {θ : K}
    (hθ : θ ∉ Set.range (algebraMap F K)) : (minpoly F θ).natDegree = 2 := by
  have : FiniteDimensional F K := Module.finite_of_finrank_eq_succ h2
  have hi : IsIntegral F θ := Algebra.IsIntegral.isIntegral θ
  have h1 := minpoly.natDegree_le (A := F) θ
  have h3 := (minpoly.two_le_natDegree_iff hi).mpr hθ
  omega

theorem monic_natDegree_two {R : Type*} [CommRing R] {f : R[X]} (hf : f.Monic)
    (hd : f.natDegree = 2) : f = X ^ 2 + C (f.coeff 1) * X + C (f.coeff 0) := by
  ext n
  rcases n with _ | _ | _ | n
  · simp
  · simp
  · simp only [coeff_add, coeff_X_pow, coeff_C_mul_X, coeff_C]
    have h := hf.leadingCoeff
    rw [Polynomial.leadingCoeff, hd] at h
    simp [h]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    simp only [coeff_add, coeff_X_pow, coeff_C_mul_X, coeff_C]
    simp

variable [NumberField F] [NumberField K]

omit [NumberField F] [NumberField K] in
theorem algebraMap_integers (r : 𝓞 F) :
    algebraMap (𝓞 K) K (algebraMap (𝓞 F) (𝓞 K) r) = algebraMap F K (algebraMap (𝓞 F) F r) := by
  rw [← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 K) K, ← IsScalarTower.algebraMap_apply (𝓞 F) F K]

omit [NumberField K] in
theorem natDegree_minpoly (h2 : Module.finrank F K = 2) {θ : 𝓞 K}
    (hθ : algebraMap (𝓞 K) K θ ∉ Set.range (algebraMap F K)) :
    (minpoly (𝓞 F) θ).natDegree = 2 := by
  have hi : IsIntegral (𝓞 F) θ := Algebra.IsIntegral.isIntegral θ
  have he := minpoly.isIntegrallyClosed_eq_field_fractions F K hi
  rw [← (minpoly.monic hi).natDegree_map (algebraMap (𝓞 F) F), ← he]
  exact natDegree_minpoly_field h2 hθ

omit [NumberField K] in
theorem minpoly_eq (h2 : Module.finrank F K = 2) {θ : 𝓞 K}
    (hθ : algebraMap (𝓞 K) K θ ∉ Set.range (algebraMap F K)) :
    minpoly (𝓞 F) θ = X ^ 2 + C ((minpoly (𝓞 F) θ).coeff 1) * X +
      C ((minpoly (𝓞 F) θ).coeff 0) :=
  monic_natDegree_two (minpoly.monic (Algebra.IsIntegral.isIntegral θ)) (natDegree_minpoly h2 hθ)

omit [NumberField K] in
theorem aeval_derivative_minpoly (h2 : Module.finrank F K = 2) {θ : 𝓞 K}
    (hθ : algebraMap (𝓞 K) K θ ∉ Set.range (algebraMap F K)) :
    aeval θ (derivative (minpoly (𝓞 F) θ)) =
      2 * θ + algebraMap (𝓞 F) (𝓞 K) ((minpoly (𝓞 F) θ).coeff 1) := by
  rw [minpoly_eq h2 hθ]
  simp
  norm_num

omit [NumberField K] in
theorem sq_aeval_derivative_minpoly (h2 : Module.finrank F K = 2) {θ : 𝓞 K}
    (hθ : algebraMap (𝓞 K) K θ ∉ Set.range (algebraMap F K)) :
    aeval θ (derivative (minpoly (𝓞 F) θ)) ^ 2 =
      algebraMap (𝓞 F) (𝓞 K) ((minpoly (𝓞 F) θ).coeff 1 ^ 2 -
        4 * (minpoly (𝓞 F) θ).coeff 0) := by
  have h0 := minpoly.aeval (𝓞 F) θ
  rw [minpoly_eq h2 hθ] at h0
  simp only [map_add, map_mul, map_pow, aeval_X, aeval_C] at h0
  rw [aeval_derivative_minpoly h2 hθ]
  simp only [map_sub, map_mul, map_pow, map_ofNat]
  linear_combination 4 * h0

omit [NumberField K] in
theorem generator_data (h2 : Module.finrank F K = 2) {β : K}
    (hβ : β ∉ Set.range (algebraMap F K)) {x : F} (hx : β ^ 2 = algebraMap F K x) (θ : 𝓞 K)
    (hθ : algebraMap (𝓞 K) K θ ∉ Set.range (algebraMap F K)) :
    Algebra.adjoin F {algebraMap (𝓞 K) K θ} = ⊤ ∧
    ∃ D : 𝓞 F, algebraMap (𝓞 F) (𝓞 K) D = aeval θ (derivative (minpoly (𝓞 F) θ)) ^ 2 ∧
      (∃ b e : 𝓞 F, D = b ^ 2 - 4 * e ∧
        aeval θ (derivative (minpoly (𝓞 F) θ)) = 2 * θ + algebraMap (𝓞 F) (𝓞 K) b) ∧
      aeval θ (derivative (minpoly (𝓞 F) θ)) ≠ 0 ∧
      ∃ c : F, c ≠ 0 ∧ algebraMap (𝓞 F) F D = c ^ 2 * x ∧
        algebraMap (𝓞 K) K (aeval θ (derivative (minpoly (𝓞 F) θ))) =
          algebraMap F K c * β := by
  refine ⟨?_, ?_⟩
  · refine eq_top_iff.mpr fun y _ => ?_
    obtain ⟨u, v, rfl⟩ := exists_coordinates h2 hθ y
    refine add_mem (Subalgebra.algebraMap_mem _ u) (mul_mem (Subalgebra.algebraMap_mem _ v)
      (Algebra.subset_adjoin rfl))
  set y := aeval θ (derivative (minpoly (𝓞 F) θ))
  set b := (minpoly (𝓞 F) θ).coeff 1
  set D := (minpoly (𝓞 F) θ).coeff 1 ^ 2 - 4 * (minpoly (𝓞 F) θ).coeff 0
  have hy : y = 2 * θ + algebraMap (𝓞 F) (𝓞 K) b := aeval_derivative_minpoly h2 hθ
  have hD : y ^ 2 = algebraMap (𝓞 F) (𝓞 K) D := sq_aeval_derivative_minpoly h2 hθ
  have hyF : algebraMap (𝓞 K) K y ∉ Set.range (algebraMap F K) := by
    rintro ⟨r, hr⟩
    apply hθ
    refine ⟨(r - algebraMap (𝓞 F) F b) / 2, ?_⟩
    rw [hy, map_add, map_mul, algebraMap_integers] at hr
    rw [map_div₀, map_sub, hr]
    simp only [map_ofNat, add_sub_cancel_right]
    have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
    exact mul_div_cancel_left₀ _ two_ne_zero
  have hsq : algebraMap (𝓞 K) K y ^ 2 = algebraMap F K (algebraMap (𝓞 F) F D) := by
    rw [← map_pow, hD, algebraMap_integers]
  obtain ⟨c, hc, hyc⟩ := exists_eq_mul_of_sq h2 two_ne_zero hβ hx hyF hsq
  refine ⟨D, hD.symm, ⟨b, _, rfl, hy⟩, ?_, c, hc, ?_, hyc⟩
  · rintro h0
    exact hyF ⟨0, by simp [h0]⟩
  · apply (algebraMap F K).injective
    rw [← hsq, hyc, map_mul, map_pow, mul_pow, hx]

end B0200
