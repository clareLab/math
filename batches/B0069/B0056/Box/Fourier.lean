module

public import B0056.Box.Basic
public import B0056.Fourier

@[expose] public section

namespace B0056

open Finset
open scoped BigOperators ComplexConjugate

noncomputable section

variable {A B : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A] [AddCommGroup B] [Fintype B]
  [DecidableEq B]

def horizontalDerivative (g : A × B → ℂ) (x a : A) (y : B) : ℂ := g (x + a, y) * conj (g (x, y))

def fourierWeight (g : A × B → ℂ) (a : A) (χ : AddChar B ℂ) : ℝ :=
  𝔼 x, ‖fourierCoeff (horizontalDerivative g x a) χ‖ ^ 2

omit [DecidableEq A] [DecidableEq B] in
theorem fourierWeight_nonneg (g : A × B → ℂ) (a : A) (χ : AddChar B ℂ) :
    0 ≤ fourierWeight g a χ :=
  Finset.expect_nonneg fun _ _ => sq_nonneg _

omit [DecidableEq A] in
theorem boxCoeff_eq_sum (g : A × B → ℂ) (a : A) (t : B) :
    boxCoeff g a t = ∑ χ, (fourierWeight g a χ : ℂ) * χ t := by
  rw [boxCoeff_eq]
  have h : ∀ x, 𝔼 y, g (x, y) * conj (g (x + a, y)) * conj (g (x, y + t)) * g (x + a, y + t) =
      ∑ χ, ((‖fourierCoeff (horizontalDerivative g x a) χ‖ ^ 2 : ℝ) : ℂ) * χ t := by
    intro x
    rw [← expect_mul_conj_shift]
    refine Finset.expect_congr rfl fun y _ => ?_
    simp only [horizontalDerivative, map_mul, Complex.conj_conj]
    ring
  simp only [h]
  rw [Finset.expect_sum_comm]
  refine Finset.sum_congr rfl fun χ _ => ?_
  rw [← Finset.expect_mul, fourierWeight, Complex.ofReal_expect]

omit [Fintype A] [DecidableEq A] [AddCommGroup B] [Fintype B] [DecidableEq B] in
theorem norm_horizontalDerivative_le (g : A × B → ℂ) (hg : ∀ z, ‖g z‖ ≤ 1) (x a : A) (y : B) :
    ‖horizontalDerivative g x a y‖ ≤ 1 := by
  rw [horizontalDerivative]
  exact norm_mul_conj_le_one (hg _) (hg _)

omit [DecidableEq A] in
theorem sum_fourierWeight_le (g : A × B → ℂ) (hg : ∀ z, ‖g z‖ ≤ 1) (a : A) :
    ∑ χ, fourierWeight g a χ ≤ 1 := by
  simp only [fourierWeight]
  rw [← Finset.expect_sum_comm]
  simp only [sum_norm_fourierCoeff_sq]
  rcases isEmpty_or_nonempty A with hA | hA
  · simp [Finset.univ_eq_empty]
  exact Finset.expect_le univ_nonempty fun x _ =>
    expect_norm_sq_le_one _ (norm_horizontalDerivative_le g hg x a)

omit [DecidableEq A] in
theorem expect_norm_boxCoeff_sq (g : A × B → ℂ) (a : A) :
    𝔼 t, ‖boxCoeff g a t‖ ^ 2 = ∑ χ, fourierWeight g a χ ^ 2 := by
  simp only [boxCoeff_eq_sum]
  rw [expect_norm_sum_sq]
  refine Finset.sum_congr rfl fun χ _ => ?_
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]

omit [DecidableEq B] in
theorem fourierWeight_eq (g : A × B → ℂ) (a : A) (χ : AddChar B ℂ) :
    (fourierWeight g a χ : ℂ) = 𝔼 y, 𝔼 t, χ t *
      ∑ ξ, ((‖fourierCoeff (verticalDerivative g y t) ξ‖ ^ 2 : ℝ) : ℂ) * ξ a := by
  have h1 : ∀ x, ((‖fourierCoeff (horizontalDerivative g x a) χ‖ ^ 2 : ℝ) : ℂ) =
      𝔼 y, 𝔼 t, χ t * (horizontalDerivative g x a y *
        conj (horizontalDerivative g x a (y + t))) := by
    intro x
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, fourierCoeff, conj_expect,
      Finset.expect_mul]
    refine Finset.expect_congr rfl fun y _ => ?_
    rw [Finset.mul_expect]
    refine (Fintype.expect_equiv (Equiv.addLeft y) _ _ (fun t => ?_)).symm
    have hχ : conj (χ y) * χ (y + t) = χ t := by rw [conj_mul_addChar, add_sub_cancel_left]
    simp only [Equiv.coe_addLeft, map_mul, Complex.conj_conj]
    rw [← hχ]
    ring
  have h2 : ∀ y t, 𝔼 x, horizontalDerivative g x a y *
      conj (horizontalDerivative g x a (y + t)) =
        ∑ ξ, ((‖fourierCoeff (verticalDerivative g y t) ξ‖ ^ 2 : ℝ) : ℂ) * ξ a := by
    intro y t
    rw [← expect_mul_conj_shift]
    refine Finset.expect_congr rfl fun x _ => ?_
    simp only [horizontalDerivative, verticalDerivative, map_mul, Complex.conj_conj]
    ring
  rw [fourierWeight, Complex.ofReal_expect]
  simp only [h1]
  rw [expect_comm_three]
  calc 𝔼 t, 𝔼 y, 𝔼 x, χ t * (horizontalDerivative g x a y *
        conj (horizontalDerivative g x a (y + t)))
      = 𝔼 y, 𝔼 t, 𝔼 x, χ t * (horizontalDerivative g x a y *
        conj (horizontalDerivative g x a (y + t))) := Finset.expect_comm _ _ _
    _ = _ := by
      refine Finset.expect_congr rfl fun y _ => Finset.expect_congr rfl fun t _ => ?_
      rw [← Finset.mul_expect, h2]

omit [DecidableEq B] in
theorem expect_fourierWeight (g : A × B → ℂ) (χ : AddChar B ℂ) :
    𝔼 a, fourierWeight g a χ ≤ (boxAvg g).re := by
  have h : ((𝔼 a, fourierWeight g a χ : ℝ) : ℂ) =
      𝔼 y, 𝔼 t, χ t * ((‖𝔼 x, verticalDerivative g y t x‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_expect]
    simp only [fourierWeight_eq]
    rw [expect_comm_three, Finset.expect_comm]
    refine Finset.expect_congr rfl fun y _ => Finset.expect_congr rfl fun t _ => ?_
    rw [← Finset.mul_expect, Finset.expect_sum_comm]
    congr 1
    have h3 : ∀ ξ : AddChar A ℂ, 𝔼 a, ((‖fourierCoeff (verticalDerivative g y t) ξ‖ ^ 2 : ℝ) :
        ℂ) * ξ a = if ξ = 0 then ((‖fourierCoeff (verticalDerivative g y t) ξ‖ ^ 2 : ℝ) : ℂ)
          else 0 := by
      intro ξ
      rw [← Finset.mul_expect, AddChar.expect_eq_ite]
      split_ifs <;> simp
    have h4 : fourierCoeff (verticalDerivative g y t) 0 = 𝔼 x, verticalDerivative g y t x := by
      simp [fourierCoeff]
    simp only [h3, Finset.sum_ite_eq', Finset.mem_univ, ite_true, h4]
  have h2 : 𝔼 a, fourierWeight g a χ ≤ ‖((𝔼 a, fourierWeight g a χ : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact le_abs_self _
  refine h2.trans ?_
  rw [h, boxAvg_eq_ofReal, Complex.ofReal_re]
  refine (RCLike.norm_expect_le (K := ℝ)).trans (Finset.expect_le_expect fun y _ => ?_)
  refine (RCLike.norm_expect_le (K := ℝ)).trans (Finset.expect_le_expect fun t _ => ?_)
  rw [norm_mul, AddChar.norm_apply, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _)]

end

end B0056
