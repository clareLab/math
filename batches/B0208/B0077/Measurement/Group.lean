module

public import B0077.Measurement.Site

@[expose] public section

namespace B0077

open Matrix
open scoped ComplexOrder

variable {m : ℕ} {D : Fin (m + 1) → ℕ} (ψ : (∀ i, Fin (D i)) → ℂ)

noncomputable def groupWeight (g : Fin (D 0 / 2)) : ℝ :=
  sortedEigenvalue ψ (2 * g) + sortedEigenvalue ψ (2 * g + 1)

noncomputable def groupSchmidtCoefficient (g : Fin (D 0 / 2)) (a : Fin 2) : ℝ :=
  Real.sqrt (sortedEigenvalue ψ (2 * g + a)) / Real.sqrt (groupWeight ψ g)

noncomputable def normalizedSchmidtVector (c : outcomeIndex (D 0)) :
    (∀ i : Fin m, Fin (D i.succ)) → ℂ :=
  (((Real.sqrt (sortedEigenvalue ψ (outcomeEquiv (D 0) c)))⁻¹ : ℝ) : ℂ) • schmidtVector ψ c

theorem inv_sqrt_mul_inv_sqrt_mul {x : ℝ} (hx : 0 < x) :
    (Real.sqrt x)⁻¹ * ((Real.sqrt x)⁻¹ * x) = 1 := by
  rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hx.le, inv_mul_cancel₀ hx.ne']

theorem sortedEigenvalue_inl (g : Fin (D 0 / 2)) (a : Fin 2) :
    sortedEigenvalue ψ (outcomeEquiv (D 0) (Sum.inl (g, a))) = sortedEigenvalue ψ (2 * g + a) := by
  rw [outcomeEquiv_inl]

theorem two_mul_add_zero (g : ℕ) : 2 * g + ((0 : Fin 2) : ℕ) = 2 * g := by simp

theorem two_mul_add_one (g : ℕ) : 2 * g + ((1 : Fin 2) : ℕ) = 2 * g + 1 := by simp

variable {ψ}

theorem star_normalizedSchmidtVector_dotProduct {c : outcomeIndex (D 0)}
    (hc : 0 < sortedEigenvalue ψ (outcomeEquiv (D 0) c)) (c' : outcomeIndex (D 0)) :
    star (normalizedSchmidtVector ψ c') ⬝ᵥ normalizedSchmidtVector ψ c =
      if c = c' then 1 else 0 := by
  rw [normalizedSchmidtVector, normalizedSchmidtVector, star_smul, smul_dotProduct,
    dotProduct_smul, star_schmidtVector_dotProduct]
  split_ifs with h
  · subst h
    have e := inv_sqrt_mul_inv_sqrt_mul hc
    simp only [star_ofReal, smul_eq_mul]
    exact_mod_cast e
  · simp

variable {g : Fin (D 0 / 2)} (hg : 0 < sortedEigenvalue ψ (2 * g + 1))
include hg

theorem pos_sortedEigenvalue_add (a : Fin 2) : 0 < sortedEigenvalue ψ (2 * g + a) := by
  have ha := a.isLt
  exact lt_of_lt_of_le hg (antitone_sortedEigenvalue ψ (by omega))

theorem pos_groupWeight : 0 < groupWeight ψ g := by
  have h := pos_sortedEigenvalue_add hg 0
  rw [two_mul_add_zero] at h
  exact add_pos h hg

theorem orthonormal_normalizedSchmidtVector :
    star (normalizedSchmidtVector ψ (Sum.inl (g, 0))) ⬝ᵥ
        normalizedSchmidtVector ψ (Sum.inl (g, 0)) = 1 ∧
      star (normalizedSchmidtVector ψ (Sum.inl (g, 1))) ⬝ᵥ
        normalizedSchmidtVector ψ (Sum.inl (g, 1)) = 1 ∧
      star (normalizedSchmidtVector ψ (Sum.inl (g, 1))) ⬝ᵥ
        normalizedSchmidtVector ψ (Sum.inl (g, 0)) = 0 := by
  have h0 : 0 < sortedEigenvalue ψ (outcomeEquiv (D 0) (Sum.inl (g, 0))) := by
    rw [sortedEigenvalue_inl]
    exact pos_sortedEigenvalue_add hg 0
  have h1 : 0 < sortedEigenvalue ψ (outcomeEquiv (D 0) (Sum.inl (g, 1))) := by
    rw [sortedEigenvalue_inl]
    exact pos_sortedEigenvalue_add hg 1
  refine ⟨?_, ?_, ?_⟩
  · rw [star_normalizedSchmidtVector_dotProduct h0]
    simp
  · rw [star_normalizedSchmidtVector_dotProduct h1]
    simp
  · rw [star_normalizedSchmidtVector_dotProduct h0]
    simp

theorem sq_groupSchmidtCoefficient (a : Fin 2) :
    groupSchmidtCoefficient ψ g a ^ 2 = sortedEigenvalue ψ (2 * g + a) / groupWeight ψ g := by
  rw [groupSchmidtCoefficient, div_pow, Real.sq_sqrt (pos_sortedEigenvalue_add hg a).le,
    Real.sq_sqrt (pos_groupWeight hg).le]

theorem pos_groupSchmidtCoefficient (a : Fin 2) : 0 < groupSchmidtCoefficient ψ g a :=
  div_pos (Real.sqrt_pos.mpr (pos_sortedEigenvalue_add hg a))
    (Real.sqrt_pos.mpr (pos_groupWeight hg))

theorem sum_sq_groupSchmidtCoefficient :
    groupSchmidtCoefficient ψ g 0 ^ 2 + groupSchmidtCoefficient ψ g 1 ^ 2 = 1 := by
  rw [sq_groupSchmidtCoefficient hg, sq_groupSchmidtCoefficient hg, ← add_div, two_mul_add_zero,
    two_mul_add_one]
  exact div_self (pos_groupWeight hg).ne'

theorem outcomeVector_inl (C : Fin (D 0 / 2) → Matrix (Fin 2) (Fin 2) ℂ) (a : Fin 2) :
    outcomeVector ψ C (Sum.inl (g, a)) = ((Real.sqrt (groupWeight ψ g) : ℝ) : ℂ) •
      pairOutcome (C g) (groupSchmidtCoefficient ψ g 0) (groupSchmidtCoefficient ψ g 1)
        (normalizedSchmidtVector ψ (Sum.inl (g, 0)))
        (normalizedSchmidtVector ψ (Sum.inl (g, 1))) a := by
  have key : ∀ b : Fin 2, Real.sqrt (groupWeight ψ g) * groupSchmidtCoefficient ψ g b *
      (Real.sqrt (sortedEigenvalue ψ (outcomeEquiv (D 0) (Sum.inl (g, b)))))⁻¹ = 1 := by
    intro b
    rw [sortedEigenvalue_inl, groupSchmidtCoefficient]
    have h1 := (Real.sqrt_pos.mpr (pos_groupWeight hg)).ne'
    have h2 := (Real.sqrt_pos.mpr (pos_sortedEigenvalue_add hg b)).ne'
    rw [mul_div_assoc', mul_div_cancel_left₀ _ h1, mul_inv_cancel₀ h2]
  have k0 : ((Real.sqrt (groupWeight ψ g) : ℝ) : ℂ) * ((groupSchmidtCoefficient ψ g 0 : ℝ) : ℂ) *
      (((Real.sqrt (sortedEigenvalue ψ (outcomeEquiv (D 0) (Sum.inl (g, 0)))))⁻¹ : ℝ) : ℂ) = 1 := by
    exact_mod_cast key 0
  have k1 : ((Real.sqrt (groupWeight ψ g) : ℝ) : ℂ) * ((groupSchmidtCoefficient ψ g 1 : ℝ) : ℂ) *
      (((Real.sqrt (sortedEigenvalue ψ (outcomeEquiv (D 0) (Sum.inl (g, 1)))))⁻¹ : ℝ) : ℂ) = 1 := by
    exact_mod_cast key 1
  rw [outcomeVector, postMeasurementVector_inl, pairOutcome, normalizedSchmidtVector,
    normalizedSchmidtVector]
  ext w
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (-(star (C g 0 a) * schmidtVector ψ (Sum.inl (g, 0)) w)) * k0 -
    (star (C g 1 a) * schmidtVector ψ (Sum.inl (g, 1)) w) * k1

variable {β : Option (Fin 4)} {C : Fin (D 0 / 2) → Matrix (Fin 2) (Fin 2) ℂ}
  (hC : C g = pairBasis (groupSchmidtCoefficient ψ g 0) (groupSchmidtCoefficient ψ g 1) β)
include hC

theorem outcomeWeight_inl (a : Fin 2) :
    outcomeWeight ψ C (Sum.inl (g, a)) = groupWeight ψ g *
      pairWeight (groupSchmidtCoefficient ψ g 0) (groupSchmidtCoefficient ψ g 1) β a := by
  obtain ⟨h₁, h₂, h₁₂⟩ := orthonormal_normalizedSchmidtVector hg
  rw [outcomeWeight, outcomeVector_inl hg, star_smul_dotProduct_smul, Complex.ofReal_re, hC,
    re_star_pairOutcome_dotProduct h₁ h₂ h₁₂, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (pos_groupWeight hg).le]

theorem groupHolevoQuantity_eq (A : Finset (Fin m)) :
    groupHolevoQuantity ψ C g A = groupWeight ψ g *
      holevoQuantity (groupSchmidtCoefficient ψ g 0) (groupSchmidtCoefficient ψ g 1) β
        (normalizedSchmidtVector ψ (Sum.inl (g, 0)))
        (normalizedSchmidtVector ψ (Sum.inl (g, 1))) A := by
  have hP := pos_groupWeight hg
  have hst := sum_sq_groupSchmidtCoefficient hg
  have hw := outcomeWeight_inl hg hC
  have hsum : ∑ a, outcomeWeight ψ C (Sum.inl (g, a)) = groupWeight ψ g := by
    simp only [hw, ← Finset.mul_sum, sum_pairWeight hst, mul_one]
  have hc : star ((Real.sqrt (groupWeight ψ g) : ℝ) : ℂ) * ((Real.sqrt (groupWeight ψ g) : ℝ) : ℂ) =
      ((groupWeight ψ g : ℝ) : ℂ) := by
    rw [star_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hP.le]
  have hρ : ∑ a, reducedState (outcomeVector ψ C (Sum.inl (g, a))) A =
      ((groupWeight ψ g : ℝ) : ℂ) • mixture (groupSchmidtCoefficient ψ g 0)
        (groupSchmidtCoefficient ψ g 1) (normalizedSchmidtVector ψ (Sum.inl (g, 0)))
        (normalizedSchmidtVector ψ (Sum.inl (g, 1))) A := by
    simp only [outcomeVector_inl hg, reducedState_smul, hc, hC]
    rw [← Finset.smul_sum, sum_reducedState_pairOutcome _ (pairBasis_mul_conjTranspose hst β)]
  have hne : ((Real.sqrt (groupWeight ψ g) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hP).ne'
  have hN : ∀ a, normalizedReducedState (outcomeVector ψ C (Sum.inl (g, a))) A =
      normalizedReducedState (pairOutcome (pairBasis (groupSchmidtCoefficient ψ g 0)
        (groupSchmidtCoefficient ψ g 1) β) (groupSchmidtCoefficient ψ g 0)
        (groupSchmidtCoefficient ψ g 1) (normalizedSchmidtVector ψ (Sum.inl (g, 0)))
        (normalizedSchmidtVector ψ (Sum.inl (g, 1))) a) A := fun a => by
    rw [outcomeVector_inl hg, normalizedReducedState_smul hne, hC]
  rw [groupHolevoQuantity, hsum, hρ, holevoQuantity]
  simp only [hw, hN]
  rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hP.ne', Complex.ofReal_one, one_smul,
    mul_sub, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun a _ => by ring

end B0077
