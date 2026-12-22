module

public import B0056.Average
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

@[expose] public section

namespace B0056

open Finset
open scoped BigOperators ComplexConjugate

noncomputable section

variable {X : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X]

def fourierCoeff (φ : X → ℂ) (ψ : AddChar X ℂ) : ℂ := 𝔼 x, φ x * conj (ψ x)

omit [DecidableEq X] in
theorem conj_mul_addChar (ψ : AddChar X ℂ) (x y : X) : conj (ψ x) * ψ y = ψ (y - x) := by
  rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, neg_add_eq_sub]

theorem sum_conj_mul_addChar (x y : X) :
    ∑ ψ : AddChar X ℂ, conj (ψ x) * ψ y = if x = y then (Fintype.card X : ℂ) else 0 := by
  simp only [conj_mul_addChar, AddChar.sum_apply_eq_ite, sub_eq_zero, eq_comm]

omit [DecidableEq X] in
theorem expect_mul_conj_addChar (ψ χ : AddChar X ℂ) :
    𝔼 t, ψ t * conj (χ t) = if ψ = χ then 1 else 0 := by
  have h : ∀ t, ψ t * conj (χ t) = (ψ - χ) t := by
    intro t
    rw [AddChar.sub_apply, AddChar.map_neg_eq_conj]
  simp only [h, AddChar.expect_eq_ite, sub_eq_zero]

theorem fourier_inversion (φ : X → ℂ) (y : X) :
    φ y = ∑ ψ, fourierCoeff φ ψ * ψ y := by
  have hc : (Fintype.card X : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h : ∀ x, ∑ ψ : AddChar X ℂ, φ x * conj (ψ x) / Fintype.card X * ψ y =
      φ x / Fintype.card X * ∑ ψ : AddChar X ℂ, conj (ψ x) * ψ y := by
    intro x
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ψ _ => ?_
    ring
  simp only [fourierCoeff, Fintype.expect_eq_sum_div_card, Finset.sum_div, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [h, sum_conj_mul_addChar, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  rw [div_mul_cancel₀ _ hc]

theorem sum_fourierCoeff_mul_conj (φ : X → ℂ) :
    ∑ ψ, fourierCoeff φ ψ * conj (fourierCoeff φ ψ) = 𝔼 x, φ x * conj (φ x) := by
  have h : ∀ x, φ x * conj (φ x) =
      ∑ ψ, conj (fourierCoeff φ ψ) * (φ x * conj (ψ x)) := by
    intro x
    have hx := congrArg conj (fourier_inversion φ x)
    rw [hx, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ψ _ => ?_
    rw [map_mul]
    ring
  simp only [h]
  rw [Finset.expect_sum_comm]
  refine Finset.sum_congr rfl fun ψ _ => ?_
  rw [← Finset.mul_expect, mul_comm]
  rfl

theorem sum_norm_fourierCoeff_sq (φ : X → ℂ) :
    ∑ ψ, ‖fourierCoeff φ ψ‖ ^ 2 = 𝔼 x, ‖φ x‖ ^ 2 := by
  have h := sum_fourierCoeff_mul_conj φ
  simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq] at h
  exact_mod_cast h

theorem expect_mul_conj_shift (φ : X → ℂ) (t : X) :
    𝔼 x, φ (x + t) * conj (φ x) = ∑ ψ, ((‖fourierCoeff φ ψ‖ ^ 2 : ℝ) : ℂ) * ψ t := by
  conv_lhs => enter [2, x]; rw [fourier_inversion φ (x + t)]
  simp only [Finset.sum_mul]
  rw [Finset.expect_sum_comm]
  refine Finset.sum_congr rfl fun ψ _ => ?_
  have h : ∀ x, fourierCoeff φ ψ * ψ (x + t) * conj (φ x) =
      fourierCoeff φ ψ * ψ t * conj (φ x * conj (ψ x)) := by
    intro x
    rw [AddChar.map_add_eq_mul, map_mul, Complex.conj_conj]
    ring
  simp only [h]
  rw [← Finset.mul_expect, ← conj_expect, ← fourierCoeff, mul_right_comm, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

omit [DecidableEq X] in
theorem expect_norm_sum_sq (c : AddChar X ℂ → ℂ) :
    𝔼 t, ‖∑ ψ, c ψ * ψ t‖ ^ 2 = ∑ ψ, ‖c ψ‖ ^ 2 := by
  have h2 : ∀ ψ χ : AddChar X ℂ, 𝔼 t, c ψ * ψ t * (conj (c χ) * conj (χ t)) =
      if ψ = χ then c ψ * conj (c χ) else 0 := by
    intro ψ χ
    have h3 : 𝔼 t, c ψ * ψ t * (conj (c χ) * conj (χ t)) =
        c ψ * conj (c χ) * 𝔼 t, ψ t * conj (χ t) := by
      rw [Finset.mul_expect]
      refine Finset.expect_congr rfl fun t _ => ?_
      ring
    rw [h3, expect_mul_conj_addChar]
    split_ifs <;> simp
  have h : 𝔼 t, (∑ ψ, c ψ * ψ t) * conj (∑ ψ, c ψ * ψ t) = ∑ ψ, c ψ * conj (c ψ) := by
    have h4 : ∀ t, (∑ ψ, c ψ * ψ t) * conj (∑ ψ, c ψ * ψ t) =
        ∑ ψ, ∑ χ, c ψ * ψ t * (conj (c χ) * conj (χ t)) := by
      intro t
      rw [map_sum, Finset.sum_mul_sum]
      simp only [map_mul]
    simp only [h4]
    rw [Finset.expect_sum_comm]
    refine Finset.sum_congr rfl fun ψ _ => ?_
    rw [Finset.expect_sum_comm]
    simp only [h2, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq] at h
  rw [← Complex.ofReal_expect] at h
  exact_mod_cast h

end

end B0056
