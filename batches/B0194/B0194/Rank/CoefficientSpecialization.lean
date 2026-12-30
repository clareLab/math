module

public import B0194.Rank.RationalPowerSeries
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public noncomputable section

namespace B0194

open Polynomial

variable {D : Type*} [DivisionRing D]

theorem exists_polynomial_coeff (f : D →+ D) (p : D[X]) :
    ∃ q : D[X], (∀ i, q.coeff i = f (p.coeff i)) ∧ evaluationAtOne q = f (evaluationAtOne p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨r, hr, he⟩ := hp
    obtain ⟨s, hs, hf⟩ := hq
    exact ⟨r + s, fun i => by rw [coeff_add, hr, hs, coeff_add, map_add],
      by rw [map_add, he, hf, map_add, map_add]⟩
  | monomial n a =>
    refine ⟨monomial n (f a), fun i => ?_, ?_⟩
    · by_cases h : n = i <;> simp [h]
    · simp [← C_mul_X_pow_eq_monomial, evaluationAtOne_X, evaluationAtOne_C]

theorem exists_subfield_projection (K : Subfield D) (r : D) (hr : r ≠ 0) :
    ∃ f : D →+ D, f r = 1 ∧ (∀ x, f x ∈ K) ∧ ∀ x ∈ K, ∀ y, f (x * y) = x * f y := by
  let : Module K D := Module.compHom D K.subtype
  let i : K →ₗ[K] D :=
    { toFun := fun x => x.val * r
      map_add' := fun x y => add_mul x.val y.val r
      map_smul' := fun x y => mul_assoc x.val y.val r }
  have hi : Function.Injective i := fun _ _ he => Subtype.ext (mul_right_cancel₀ hr he)
  obtain ⟨g, hg⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let f := K.subtype.toAddMonoidHom.comp g.toAddMonoidHom
  refine ⟨f, ?_, fun x => (g x).property, ?_⟩
  · have he : g (i 1) = 1 := DFunLike.congr_fun hg 1
    rw [show i 1 = r from one_mul _] at he
    exact congrArg Subtype.val he
  · intro x hx y
    exact congrArg Subtype.val (g.map_smul (⟨x, hx⟩ : K) y)

theorem RegularAtOne.mem_subfield {x : D} {F : PowerSeries D} (h : RegularAtOne F x)
    (K : Subfield D) (hf : ∀ i, PowerSeries.coeff i F ∈ K) : x ∈ K := by
  obtain ⟨p, q, hq, hp, he⟩ := h
  obtain ⟨f, h1, hm, hl⟩ := exists_subfield_projection K _ hq
  obtain ⟨r, hr, hr'⟩ := exists_polynomial_coeff f p
  obtain ⟨s, hs, hs'⟩ := exists_polynomial_coeff f q
  have hh : RegularAtOne F (f (evaluationAtOne p)) := by
    refine ⟨r, s, by rw [hs', h1]; exact one_ne_zero, ?_, by rw [hs', h1, mul_one, hr']⟩
    apply PowerSeries.ext
    intro n
    rw [PowerSeries.coeff_mul, coeff_coe, hr, ← coeff_coe, ← hp, PowerSeries.coeff_mul,
      map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [coeff_coe, hs, hl _ (hf _), coeff_coe]
  rw [RegularAtOne.unique (x := x) ⟨p, q, hq, hp, he⟩ hh]
  exact hm _

end B0194
