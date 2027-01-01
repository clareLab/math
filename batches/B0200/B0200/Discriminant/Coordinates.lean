module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

public section

namespace B0200

open NumberField

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

theorem coordinates_eq_zero {β : K} (hβ : β ∉ Set.range (algebraMap F K)) {u v : F}
    (h : algebraMap F K u + algebraMap F K v * β = 0) : u = 0 ∧ v = 0 := by
  by_cases hv : v = 0
  · subst hv
    simpa using h
  · exfalso
    apply hβ
    refine ⟨-u / v, ?_⟩
    have hv' : algebraMap F K v ≠ 0 := (map_ne_zero _).mpr hv
    rw [map_div₀, map_neg, div_eq_iff hv']
    linear_combination -h

theorem coordinates_unique {β : K} (hβ : β ∉ Set.range (algebraMap F K)) {u v u' v' : F}
    (h : algebraMap F K u + algebraMap F K v * β = algebraMap F K u' + algebraMap F K v' * β) :
    u = u' ∧ v = v' := by
  have h' := coordinates_eq_zero hβ (u := u - u') (v := v - v') (by
    rw [map_sub, map_sub]
    linear_combination h)
  exact ⟨sub_eq_zero.mp h'.1, sub_eq_zero.mp h'.2⟩

theorem exists_coordinates (h2 : Module.finrank F K = 2) {β : K}
    (hβ : β ∉ Set.range (algebraMap F K)) (y : K) :
    ∃ u v : F, y = algebraMap F K u + algebraMap F K v * β := by
  have : FiniteDimensional F K := Module.finite_of_finrank_eq_succ h2
  let f : F × F →ₗ[F] K := (Algebra.linearMap F K).coprod (LinearMap.toSpanSingleton F K β)
  have hf (w : F × F) : f w = algebraMap F K w.1 + algebraMap F K w.2 * β := by
    simp [f, Algebra.smul_def]
  have hi : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    rw [hf] at hw
    have h := coordinates_eq_zero hβ hw
    exact Prod.ext h.1 h.2
  have hs : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [h2])).mp hi
  obtain ⟨w, hw⟩ := hs y
  exact ⟨w.1, w.2, by rw [← hw, hf]⟩

theorem exists_eq_mul_of_sq (h2 : Module.finrank F K = 2) (hF : (2 : F) ≠ 0) {β : K}
    (hβ : β ∉ Set.range (algebraMap F K)) {x : F} (hx : β ^ 2 = algebraMap F K x) {y : K}
    (hy : y ∉ Set.range (algebraMap F K)) {s : F} (hs : y ^ 2 = algebraMap F K s) :
    ∃ c : F, c ≠ 0 ∧ y = algebraMap F K c * β := by
  obtain ⟨u, v, rfl⟩ := exists_coordinates h2 hβ y
  have h := coordinates_eq_zero hβ (u := u ^ 2 + v ^ 2 * x - s) (v := 2 * u * v) (by
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat]
    linear_combination hs - algebraMap F K v ^ 2 * hx)
  have huv : u * v = 0 := by
    have h' : (2 : F) * (u * v) = 0 := by rw [← mul_assoc]; exact h.2
    exact (mul_eq_zero.mp h').resolve_left hF
  rcases mul_eq_zero.mp huv with hu | hv
  · subst hu
    refine ⟨v, ?_, by simp⟩
    rintro rfl
    exact hy ⟨0, by simp⟩
  · subst hv
    exact absurd ⟨u, by simp⟩ hy

theorem isIntegral_of_map {r : F} (h : IsIntegral ℤ (algebraMap F K r)) : IsIntegral ℤ r :=
  (isIntegral_algHom_iff (algebraMap F K).toIntAlgHom (algebraMap F K).injective).mp h

end B0200
