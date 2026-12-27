module

public import B0031.Products
public import B0031.Holder
public import B0031.Numerics
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

@[expose] public section

namespace B0031

open Statements Complex Matrix
open scoped ComplexOrder

noncomputable section

theorem marginal_cutAB (n : ℕ) (σ : Matrix (Fin n → Word) (Fin n → Word) ℂ) :
    marginal cutAB σ = margOf (cutEquiv eAB n) σ := by rfl

theorem marginal_cutAC (n : ℕ) (σ : Matrix (Fin n → Word) (Fin n → Word) ℂ) :
    marginal cutAC σ = margOf (cutEquiv eAC n) σ := by rfl

private theorem dvec_differentiable (x : Word) : Differentiable ℂ (fun z => dvec z x) := by
  unfold dvec
  fun_prop

private theorem dvecPow_differentiable (n : ℕ) (y : Fin n → Word) :
    Differentiable ℂ (fun z => dvecPow n z y) := by
  unfold dvecPow
  exact Differentiable.fun_finsetProd fun i _ => dvec_differentiable (y i)

theorem overlap_differentiable (n : ℕ) (σ : Matrix (Fin n → Word) (Fin n → Word) ℂ) :
    Differentiable ℂ (overlap n σ) := by
  have hdef : overlap n σ = fun z => ∑ x, star (statePow n) x * ∑ y, σ x y * dvecPow n z y := rfl
  have hin : ∀ x, Differentiable ℂ (fun z => ∑ y, σ x y * dvecPow n z y) := fun x =>
    Differentiable.fun_sum fun y _ => (dvecPow_differentiable n y).const_mul (σ x y)
  have hs : Differentiable ℂ
      (fun z => ∑ x, star (statePow n) x * ∑ y, σ x y * dvecPow n z y) :=
    Differentiable.fun_sum fun x _ => (hin x).const_mul (star (statePow n) x)
  rw [hdef]
  exact hs

theorem overlap_zero (n : ℕ) (σ : Matrix (Fin n → Word) (Fin n → Word) ℂ) :
    overlap n σ 0 = star (statePow n) ⬝ᵥ (σ *ᵥ statePow n) := by
  rw [overlap, dvecPow_zero]

theorem norm_overlap_le_growth {n : ℕ} {σ : Matrix (Fin n → Word) (Fin n → Word) ℂ}
    (hσ : σ.PosSemidef)
    (htr : σ.trace.re ≤ 1) (z : ℂ) :
    ‖overlap n σ z‖ ≤
      Real.sqrt (overlap n σ 0).re * Real.exp (n * (Real.log 3 ^ 2 / 4) * z.re ^ 2) := by
  have hcs := psd_cauchy_schwarz hσ (statePow n) (dvecPow n z)
  have hq := quad_le_trace hσ (dvecPow n z)
  have hnorm := re_normSq_dvecPow n z
  have hc1 : 0 ≤ Real.cosh (z.re * Real.log 3) := (Real.cosh_pos _).le
  have hcn : 0 ≤ Real.cosh (z.re * Real.log 3) ^ n := pow_nonneg hc1 n
  have hcosh := Real.cosh_le_exp_half_sq (z.re * Real.log 3)
  have hpow : Real.cosh (z.re * Real.log 3) ^ n ≤ Real.exp ((z.re * Real.log 3) ^ 2 / 2) ^ n :=
    pow_le_pow_left₀ hc1 hcosh n
  have hE2 : Real.exp ((z.re * Real.log 3) ^ 2 / 2) ^ n =
      Real.exp (n * (Real.log 3 ^ 2 / 4) * z.re ^ 2) *
        Real.exp (n * (Real.log 3 ^ 2 / 4) * z.re ^ 2) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  have hQ : (star (dvecPow n z) ⬝ᵥ (σ *ᵥ dvecPow n z)).re ≤
      Real.exp (n * (Real.log 3 ^ 2 / 4) * z.re ^ 2) *
        Real.exp (n * (Real.log 3 ^ 2 / 4) * z.re ^ 2) := by
    calc (star (dvecPow n z) ⬝ᵥ (σ *ᵥ dvecPow n z)).re
        ≤ σ.trace.re * (star (dvecPow n z) ⬝ᵥ dvecPow n z).re := hq
      _ = σ.trace.re * Real.cosh (z.re * Real.log 3) ^ n := by rw [hnorm]
      _ ≤ 1 * Real.cosh (z.re * Real.log 3) ^ n := mul_le_mul_of_nonneg_right htr hcn
      _ = Real.cosh (z.re * Real.log 3) ^ n := one_mul _
      _ ≤ _ := hpow.trans hE2.le
  have hsq : Real.sqrt (star (dvecPow n z) ⬝ᵥ (σ *ᵥ dvecPow n z)).re ≤
      Real.exp (n * (Real.log 3 ^ 2 / 4) * z.re ^ 2) := by
    calc Real.sqrt (star (dvecPow n z) ⬝ᵥ (σ *ᵥ dvecPow n z)).re
        ≤ Real.sqrt (Real.exp (n * (Real.log 3 ^ 2 / 4) * z.re ^ 2) *
            Real.exp (n * (Real.log 3 ^ 2 / 4) * z.re ^ 2)) := Real.sqrt_le_sqrt hQ
      _ = Real.exp (n * (Real.log 3 ^ 2 / 4) * z.re ^ 2) :=
        Real.sqrt_mul_self (Real.exp_pos _).le
  have h0 : overlap n σ 0 = star (statePow n) ⬝ᵥ (σ *ᵥ statePow n) := overlap_zero n σ
  calc ‖overlap n σ z‖ = ‖star (statePow n) ⬝ᵥ (σ *ᵥ dvecPow n z)‖ := rfl
    _ ≤ Real.sqrt (star (statePow n) ⬝ᵥ (σ *ᵥ statePow n)).re *
          Real.sqrt (star (dvecPow n z) ⬝ᵥ (σ *ᵥ dvecPow n z)).re := hcs
    _ ≤ Real.sqrt (star (statePow n) ⬝ᵥ (σ *ᵥ statePow n)).re *
          Real.exp (n * (Real.log 3 ^ 2 / 4) * z.re ^ 2) :=
        mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)
    _ = Real.sqrt (overlap n σ 0).re * Real.exp (n * (Real.log 3 ^ 2 / 4) * z.re ^ 2) := by
        rw [h0]

theorem norm_overlap_quarter_le {n : ℕ} {σ : Matrix (Fin n → Word) (Fin n → Word) ℂ}
    (hσ : σ.PosSemidef)
    (hAB : (marginal cutAB σ * marginal cutAB σ).trace.re ≤ Real.exp (-(n * rate)))
    (y : ℝ) :
    ‖overlap n σ (1 / 4 + y * I)‖ ≤
      Real.sqrt (overlap n σ 0).re * Real.exp (n * (1 / 1000) / 4) := by
  have key := holder_bipartite (cutEquiv eAB n) hσ uJ uJ_orthonormal vJ vJ_normalised
    (fun J => lamJ J (1 / 4 + y * I)) (dvecPow n (1 / 4 + y * I))
    (fun a c => dvecPow_cutAB n (1 / 4 + y * I) a c) (statePow n)
  have hP0 : 0 ≤ (marginal cutAB σ * marginal cutAB σ).trace.re := by
    rw [marginal_cutAB, purity_eq (margOf_posSemidef (cutEquiv eAB n) hσ).isHermitian]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hP4 : (marginal cutAB σ * marginal cutAB σ).trace.re ^ ((1 : ℝ) / 4) ≤
      Real.exp (-(n * rate) * (1 / 4)) := by
    rw [Real.exp_mul]
    exact Real.rpow_le_rpow hP0 hAB (by norm_num)
  have hS : (∑ J : Fin n → Fin 4, ‖lamJ J (1 / 4 + y * I)‖ ^ ((4 : ℝ) / 3)) ^ ((3 : ℝ) / 4) =
      Real.exp ((Real.log 2 + Real.log 3 / 2) * ((n : ℝ) / 4)) := by
    rw [lamJ_rpow_sum, ← exp_entropy, ← Real.exp_mul]
  have he : -(n * rate) * (1 / 4) + (Real.log 2 + Real.log 3 / 2) * ((n : ℝ) / 4) =
      (n : ℝ) * (1 / 1000) / 4 := by
    unfold rate
    ring
  calc ‖overlap n σ (1 / 4 + y * I)‖
      ≤ Real.sqrt (star (statePow n) ⬝ᵥ (σ *ᵥ statePow n)).re *
          (margOf (cutEquiv eAB n) σ * margOf (cutEquiv eAB n) σ).trace.re ^ ((1 : ℝ) / 4) *
          (∑ J : Fin n → Fin 4, ‖lamJ J (1 / 4 + y * I)‖ ^ ((4 : ℝ) / 3)) ^ ((3 : ℝ) / 4) :=
        key
    _ = Real.sqrt (overlap n σ 0).re *
          (marginal cutAB σ * marginal cutAB σ).trace.re ^ ((1 : ℝ) / 4) *
          Real.exp ((Real.log 2 + Real.log 3 / 2) * ((n : ℝ) / 4)) := by
        rw [hS, marginal_cutAB, overlap_zero]
    _ ≤ Real.sqrt (overlap n σ 0).re * Real.exp (-(n * rate) * (1 / 4)) *
          Real.exp ((Real.log 2 + Real.log 3 / 2) * ((n : ℝ) / 4)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP4 (Real.sqrt_nonneg _))
          (Real.exp_pos _).le
    _ = Real.sqrt (overlap n σ 0).re * Real.exp (n * (1 / 1000) / 4) := by
        rw [mul_assoc, ← Real.exp_add, he]

theorem norm_overlap_axis_le {n : ℕ} {σ : Matrix (Fin n → Word) (Fin n → Word) ℂ}
    (hσ : σ.PosSemidef)
    (hAC : (marginal cutAC σ * marginal cutAC σ).trace.re ≤ Real.exp (-(n * rate)))
    (t : ℝ) (h₁ : 15 ≤ Real.exp (-4 * Real.pi * t))
    (h₂ : Real.exp (-4 * Real.pi * t) ≤ 65537) :
    ‖overlap n σ (t * I)‖ ≤ Real.sqrt (overlap n σ 0).re * Real.exp (-(n * (9 / 1000))) := by
  have key := holder_bipartite (cutEquiv eAC n) hσ uJ uJ_orthonormal vJ vJ_normalised
    (fun J => kapJ J t) (dvecPow n (t * I)) (fun a c => dvecPow_cutAC n t a c) (statePow n)
  have hP0 : 0 ≤ (marginal cutAC σ * marginal cutAC σ).trace.re := by
    rw [marginal_cutAC, purity_eq (margOf_posSemidef (cutEquiv eAC n) hσ).isHermitian]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hP4 : (marginal cutAC σ * marginal cutAC σ).trace.re ^ ((1 : ℝ) / 4) ≤
      Real.exp (-(n * rate) * (1 / 4)) := by
    rw [Real.exp_mul]
    exact Real.rpow_le_rpow hP0 hAC (by norm_num)
  have hX0 : 0 ≤ phi (pval t) := by
    obtain ⟨hlo, hhi⟩ := pval_bounds t h₁ h₂
    have e1 := Real.rpow_nonneg (show (0 : ℝ) ≤ pval t by linarith) ((2 : ℝ) / 3)
    have e2 := Real.rpow_nonneg
      (show (0 : ℝ) ≤ (1 - pval t) / 3 from div_nonneg (by linarith) (by norm_num)) ((2 : ℝ) / 3)
    simp only [phi]
    linarith
  have hXn : (phi (pval t) ^ n) ^ ((3 : ℝ) / 4) = (phi (pval t) ^ 3) ^ ((n : ℝ) / 4) := by
    rw [← Real.rpow_natCast (phi (pval t)) n, ← Real.rpow_mul hX0,
      ← Real.rpow_natCast (phi (pval t)) 3, ← Real.rpow_mul hX0]
    congr 1
    push_cast
    ring
  have hK : (∑ J : Fin n → Fin 4, ‖kapJ J t‖ ^ ((4 : ℝ) / 3)) ^ ((3 : ℝ) / 4) ≤
      Real.exp ((Real.log 2 + Real.log 3 / 2 + -(37 / 1000)) * ((n : ℝ) / 4)) := by
    rw [kapJ_rpow_sum, hXn]
    calc (phi (pval t) ^ 3) ^ ((n : ℝ) / 4)
        ≤ (2 * Real.sqrt 3 * Real.exp (-(37 / 1000))) ^ ((n : ℝ) / 4) :=
          Real.rpow_le_rpow (pow_nonneg hX0 3) (phi_cube_le t h₁ h₂) (by positivity)
      _ = Real.exp ((Real.log 2 + Real.log 3 / 2 + -(37 / 1000)) * ((n : ℝ) / 4)) := by
          rw [← exp_entropy, ← Real.exp_add, ← Real.exp_mul]
  have hK0 : 0 ≤ (∑ J : Fin n → Fin 4, ‖kapJ J t‖ ^ ((4 : ℝ) / 3)) ^ ((3 : ℝ) / 4) :=
    Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) _
  have he : -(n * rate) * (1 / 4) +
      (Real.log 2 + Real.log 3 / 2 + -(37 / 1000)) * ((n : ℝ) / 4) =
      -((n : ℝ) * (9 / 1000)) := by
    unfold rate
    ring
  calc ‖overlap n σ (t * I)‖
      ≤ Real.sqrt (star (statePow n) ⬝ᵥ (σ *ᵥ statePow n)).re *
          (margOf (cutEquiv eAC n) σ * margOf (cutEquiv eAC n) σ).trace.re ^ ((1 : ℝ) / 4) *
          (∑ J : Fin n → Fin 4, ‖kapJ J t‖ ^ ((4 : ℝ) / 3)) ^ ((3 : ℝ) / 4) :=
        key
    _ = Real.sqrt (overlap n σ 0).re *
          (marginal cutAC σ * marginal cutAC σ).trace.re ^ ((1 : ℝ) / 4) *
          (∑ J : Fin n → Fin 4, ‖kapJ J t‖ ^ ((4 : ℝ) / 3)) ^ ((3 : ℝ) / 4) := by
        rw [marginal_cutAC, overlap_zero]
    _ ≤ Real.sqrt (overlap n σ 0).re * Real.exp (-(n * rate) * (1 / 4)) *
          Real.exp ((Real.log 2 + Real.log 3 / 2 + -(37 / 1000)) * ((n : ℝ) / 4)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hP4 (Real.sqrt_nonneg _)) hK hK0
          (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)
    _ = Real.sqrt (overlap n σ 0).re * Real.exp (-(n * (9 / 1000))) := by
        rw [mul_assoc, ← Real.exp_add, he]

end

end B0031
