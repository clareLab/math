module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Exponential

@[expose] public section

namespace B0142

open Matrix Finset Real
open scoped Nat RealInnerProductSpace

theorem hasSum_exp_series (x : ℝ) : HasSum (fun n : ℕ ↦ x ^ n / n !) (exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

noncomputable def rotationSeriesCoeff (n : ℕ) : ℝ :=
  1 - 4 / 2 ^ n + (if n = 0 then 3 else 0) + (if n = 1 then 1 else 0)

theorem rotationSeriesCoeff_nonneg (n : ℕ) : 0 ≤ rotationSeriesCoeff n := by
  unfold rotationSeriesCoeff
  rcases n with _ | _ | n
  · norm_num
  · norm_num
  · have h : (4 : ℝ) / 2 ^ (n + 2) ≤ 1 := by
      rw [div_le_one (by positivity), pow_add]
      have : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
      nlinarith
    simp only [add_eq_zero, one_ne_zero, and_false, ite_false, Nat.add_eq_one_iff]
    norm_num
    linarith

theorem hasSum_rotationSeriesCoeff (x : ℝ) :
    HasSum (fun n : ℕ ↦ rotationSeriesCoeff n * (x ^ n / n !))
      (exp x + 3 + x - 4 * exp (x / 2)) := by
  have h1 := hasSum_exp_series x
  have h2 := (hasSum_exp_series (x / 2)).mul_left 4
  have h3 : HasSum (fun n : ℕ ↦ if n = 0 then (3 : ℝ) else 0) 3 := hasSum_ite_eq 0 3
  have h4 : HasSum (fun n : ℕ ↦ if n = 1 then x else 0) x := hasSum_ite_eq 1 x
  convert ((h1.sub h2).add h3).add h4 using 1
  · funext n
    rcases n with _ | _ | n <;> simp [rotationSeriesCoeff, div_pow] <;> field_simp
  · ring

theorem sum_mul_mul_pow_inner_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (a : Fin m → ℝ) (t : Fin m → E) (n : ℕ) :
    0 ≤ ∑ k, ∑ l, a k * a l * ⟪t k, t l⟫ ^ n := by
  have hpow : ∀ n : ℕ, (Matrix.of fun k l : Fin m ↦ ⟪t k, t l⟫ ^ n).PosSemidef := by
    intro n
    induction n with
    | zero =>
      convert posSemidef_vecMulVec_self_star (fun _ : Fin m ↦ (1 : ℝ)) using 1
      ext k l
      simp [vecMulVec_apply]
    | succ n ih =>
      have h := (posSemidef_gram ℝ t).hadamard ih
      convert h using 1
      ext k l
      simp [gram, pow_succ, mul_comm]
  have h := (hpow n).dotProduct_mulVec_nonneg a
  simp only [star_trivial, dotProduct, mulVec, of_apply, Finset.mul_sum] at h
  convert h using 2 with k _
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  ring

theorem sum_mul_mul_rotationSeries_nonneg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} (a : Fin m → ℝ) (t : Fin m → E) :
    0 ≤ ∑ k, ∑ l, a k * a l *
      (exp ⟪t k, t l⟫ + 3 + ⟪t k, t l⟫ - 4 * exp (⟪t k, t l⟫ / 2)) := by
  have h : HasSum (fun n : ℕ ↦ rotationSeriesCoeff n / n ! *
      ∑ k, ∑ l, a k * a l * ⟪t k, t l⟫ ^ n)
      (∑ k, ∑ l, a k * a l *
        (exp ⟪t k, t l⟫ + 3 + ⟪t k, t l⟫ - 4 * exp (⟪t k, t l⟫ / 2))) := by
    have hs := hasSum_sum fun k (_ : k ∈ (univ : Finset (Fin m))) ↦
      hasSum_sum fun l (_ : l ∈ (univ : Finset (Fin m))) ↦
        (hasSum_rotationSeriesCoeff ⟪t k, t l⟫).mul_left (a k * a l)
    convert hs using 1
    funext n
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  exact h.nonneg fun n ↦ mul_nonneg
    (div_nonneg (rotationSeriesCoeff_nonneg n) (Nat.cast_nonneg _))
    (sum_mul_mul_pow_inner_nonneg a t n)

end B0142
