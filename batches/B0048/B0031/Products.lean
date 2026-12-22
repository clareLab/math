module

public import B0031.SingleCopy
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Basic.Complex.BigOperators

@[expose] public section

namespace B0031

open Statements Complex Matrix

noncomputable section

private theorem rpow43_cube {x : ℝ} (hx : 0 ≤ x) : (x ^ ((4 : ℝ) / 3)) ^ 3 = x ^ 4 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

private theorem norm_rpow_eq_normSq (w : ℂ) :
    ‖w‖ ^ ((4 : ℝ) / 3) = Complex.normSq w ^ ((2 : ℝ) / 3) := by
  rw [Complex.normSq_eq_norm_sq, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg w)]
  norm_num

private theorem sum_norm_prod_rpow {n : ℕ} (g : Fin 4 → ℂ) :
    ∑ J : Fin n → Fin 4, ‖∏ i, g (J i)‖ ^ ((4 : ℝ) / 3) =
      (∑ j, ‖g j‖ ^ ((4 : ℝ) / 3)) ^ n := by
  rw [Fintype.sum_pow]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [Complex.norm_prod]
  exact (Real.finsetProd_rpow Finset.univ (fun i => ‖g (J i)‖) (fun i _ => norm_nonneg _) _).symm

private theorem pow_rpow_three_quarters {S : ℝ} (n : ℕ) (hS : 0 ≤ S)
    (h3 : S ^ 3 = 2 * Real.sqrt 3) :
    (S ^ n) ^ ((3 : ℝ) / 4) = (2 * Real.sqrt 3) ^ ((n : ℝ) / 4) := by
  rw [← h3, ← Real.rpow_natCast S n, ← Real.rpow_mul hS, ← Real.rpow_natCast S 3,
    ← Real.rpow_mul hS]
  congr 1
  push_cast
  ring

private theorem re_quarter (y : ℝ) : (1 / 4 + y * I : ℂ).re = 1 / 4 := by
  simp

private theorem exp_halfLogThree : Real.exp halfLogThree = Real.sqrt 3 := by
  show Real.exp (Real.log 3 / 2) = Real.sqrt 3
  rw [← Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.exp_log (by positivity)]

private theorem exp_quarter_pow : Real.exp (halfLogThree * (1 / 4)) ^ 4 = Real.sqrt 3 := by
  calc Real.exp (halfLogThree * (1 / 4)) ^ 4
      = Real.exp (halfLogThree * (1 / 4) + halfLogThree * (1 / 4) + halfLogThree * (1 / 4) +
          halfLogThree * (1 / 4)) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_add]
        ring
      _ = Real.exp halfLogThree := by
        congr 1
        ring
      _ = Real.sqrt 3 := exp_halfLogThree

private theorem norm_lam_quarter_zero (y : ℝ) :
    ‖lam 0 (1 / 4 + y * I)‖ = Real.exp (halfLogThree * (1 / 4)) / Real.sqrt 2 := by
  rw [norm_lam, ite_eq_left rfl, re_quarter]

private theorem norm_lam_quarter_ne {j : Fin 4} (hj : j ≠ 0) (y : ℝ) :
    ‖lam j (1 / 4 + y * I)‖ = (Real.exp (halfLogThree * (1 / 4)))⁻¹ / Real.sqrt 6 := by
  rw [norm_lam, ite_eq_right hj, re_quarter, Real.exp_neg]

theorem dvecPow_cutAB (n : ℕ) (z : ℂ) (a c : Fin n → Pair) :
    dvecPow n z (fun i => cutAB (a i) (c i)) =
      ∑ J : Fin n → Fin 4, lamJ J z * uJ J a * vJ J c := by
  calc dvecPow n z (fun i => cutAB (a i) (c i))
      = ∏ i, ∑ j, lam j z * uvec j (a i) * vvec j (c i) := by
        show ∏ i, dvec z (cutAB (a i) (c i)) = _
        exact Finset.prod_congr rfl fun i _ => dvec_cutAB z (a i) (c i)
      _ = ∑ J : Fin n → Fin 4, ∏ i, lam (J i) z * uvec (J i) (a i) * vvec (J i) (c i) :=
        Fintype.prod_sum fun i j => lam j z * uvec j (a i) * vvec j (c i)
      _ = ∑ J : Fin n → Fin 4, lamJ J z * uJ J a * vJ J c := by
        refine Finset.sum_congr rfl fun J _ => ?_
        show _ = (∏ i, lam (J i) z) * (∏ i, uvec (J i) (a i)) * ∏ i, vvec (J i) (c i)
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]

theorem dvecPow_cutAC (n : ℕ) (t : ℝ) (a c : Fin n → Pair) :
    dvecPow n (t * I) (fun i => cutAC (a i) (c i)) =
      ∑ J : Fin n → Fin 4, kapJ J t * uJ J a * vJ J c := by
  calc dvecPow n (t * I) (fun i => cutAC (a i) (c i))
      = ∏ i, ∑ j, kap j t * uvec j (a i) * vvec j (c i) := by
        show ∏ i, dvec (t * I) (cutAC (a i) (c i)) = _
        exact Finset.prod_congr rfl fun i _ => dvec_cutAC t (a i) (c i)
      _ = ∑ J : Fin n → Fin 4, ∏ i, kap (J i) t * uvec (J i) (a i) * vvec (J i) (c i) :=
        Fintype.prod_sum fun i j => kap j t * uvec j (a i) * vvec j (c i)
      _ = ∑ J : Fin n → Fin 4, kapJ J t * uJ J a * vJ J c := by
        refine Finset.sum_congr rfl fun J _ => ?_
        show _ = (∏ i, kap (J i) t) * (∏ i, uvec (J i) (a i)) * ∏ i, vvec (J i) (c i)
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]

theorem uJ_orthonormal {n : ℕ} (J K : Fin n → Fin 4) :
    star (uJ J) ⬝ᵥ uJ K = if J = K then 1 else 0 := by
  calc star (uJ J) ⬝ᵥ uJ K
      = ∑ α : Fin n → Pair, ∏ i, star (uvec (J i) (α i)) * uvec (K i) (α i) := by
        show ∑ α : Fin n → Pair, star (∏ i, uvec (J i) (α i)) * ∏ i, uvec (K i) (α i) = _
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [star_prod, Finset.prod_mul_distrib]
      _ = ∏ i, ∑ p, star (uvec (J i) p) * uvec (K i) p :=
        (Fintype.prod_sum fun i p => star (uvec (J i) p) * uvec (K i) p).symm
      _ = ∏ i, if J i = K i then (1 : ℂ) else 0 :=
        Finset.prod_congr rfl fun i _ => uvec_orthonormal (J i) (K i)
      _ = if J = K then 1 else 0 := by
        by_cases h : J = K
        · rw [ite_eq_left h]
          exact Finset.prod_eq_one fun i _ => ite_eq_left (congrFun h i)
        · rw [ite_eq_right h]
          obtain ⟨i, hi⟩ := Function.ne_iff.mp h
          exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

theorem vJ_normalised {n : ℕ} (J : Fin n → Fin 4) : star (vJ J) ⬝ᵥ vJ J = 1 := by
  calc star (vJ J) ⬝ᵥ vJ J
      = ∑ γ : Fin n → Pair, ∏ i, star (vvec (J i) (γ i)) * vvec (J i) (γ i) := by
        show ∑ γ : Fin n → Pair, star (∏ i, vvec (J i) (γ i)) * ∏ i, vvec (J i) (γ i) = _
        refine Finset.sum_congr rfl fun γ _ => ?_
        rw [star_prod, Finset.prod_mul_distrib]
      _ = ∏ i, ∑ p, star (vvec (J i) p) * vvec (J i) p :=
        (Fintype.prod_sum fun i p => star (vvec (J i) p) * vvec (J i) p).symm
      _ = 1 := Finset.prod_eq_one fun i _ => vvec_normalised (J i)

theorem dvecPow_zero (n : ℕ) : dvecPow n 0 = statePow n := by
  funext x
  show ∏ i, dvec 0 (x i) = ∏ i, state (x i)
  rw [dvec_zero]

theorem re_normSq_dvecPow (n : ℕ) (z : ℂ) :
    (star (dvecPow n z) ⬝ᵥ dvecPow n z).re = Real.cosh (z.re * Real.log 3) ^ n := by
  have h : star (dvecPow n z) ⬝ᵥ dvecPow n z =
      ((Real.cosh (z.re * Real.log 3) ^ n : ℝ) : ℂ) := by
    calc star (dvecPow n z) ⬝ᵥ dvecPow n z
        = ∑ x : Fin n → Word, ∏ i, (Complex.normSq (dvec z (x i)) : ℂ) := by
          show ∑ x : Fin n → Word, star (∏ i, dvec z (x i)) * ∏ i, dvec z (x i) = _
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [star_prod, ← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun i _ =>
            (Complex.normSq_eq_conj_mul_self (z := dvec z (x i))).symm
        _ = (∑ w : Word, (Complex.normSq (dvec z w) : ℂ)) ^ n :=
          (Fintype.sum_pow (fun w => (Complex.normSq (dvec z w) : ℂ)) n).symm
        _ = ((Real.cosh (z.re * Real.log 3) ^ n : ℝ) : ℂ) := by
          rw [← Complex.ofReal_sum, sum_normSq_dvec, Complex.ofReal_pow]
  rw [h, Complex.ofReal_re]

theorem lamJ_rpow_sum (n : ℕ) (y : ℝ) :
    (∑ J : Fin n → Fin 4, ‖lamJ J (1 / 4 + y * I)‖ ^ ((4 : ℝ) / 3)) ^ ((3 : ℝ) / 4) =
      (2 * Real.sqrt 3) ^ ((n : ℝ) / 4) := by
  have hsum : ∑ J : Fin n → Fin 4, ‖lamJ J (1 / 4 + y * I)‖ ^ ((4 : ℝ) / 3) =
      (∑ j, ‖lam j (1 / 4 + y * I)‖ ^ ((4 : ℝ) / 3)) ^ n :=
    sum_norm_prod_rpow fun j => lam j (1 / 4 + y * I)
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h24 : Real.sqrt 2 ^ 4 = 4 := by linear_combination (Real.sqrt 2 ^ 2 + 2) * h2
  have h64 : Real.sqrt 6 ^ 4 = 36 := by linear_combination (Real.sqrt 6 ^ 2 + 6) * h6
  have hinv : (Real.sqrt 3)⁻¹ = Real.sqrt 3 / 3 :=
    inv_eq_of_mul_eq_one_right (by linear_combination (1 / 3 : ℝ) * h3)
  have ha : 0 ≤ Real.exp (halfLogThree * (1 / 4)) / Real.sqrt 2 := by positivity
  have hb : 0 ≤ (Real.exp (halfLogThree * (1 / 4)))⁻¹ / Real.sqrt 6 := by positivity
  have ha4 : (Real.exp (halfLogThree * (1 / 4)) / Real.sqrt 2) ^ 4 = Real.sqrt 3 / 4 := by
    rw [div_pow, exp_quarter_pow, h24]
  have hb4 : ((Real.exp (halfLogThree * (1 / 4)))⁻¹ / Real.sqrt 6) ^ 4 = Real.sqrt 3 / 108 := by
    rw [div_pow, inv_pow, exp_quarter_pow, h64, hinv]
    ring
  have hA3 : ((Real.exp (halfLogThree * (1 / 4)) / Real.sqrt 2) ^ ((4 : ℝ) / 3)) ^ 3 =
      Real.sqrt 3 / 4 := by
    rw [rpow43_cube ha, ha4]
  have hB3 : (3 * ((Real.exp (halfLogThree * (1 / 4)))⁻¹ / Real.sqrt 6) ^ ((4 : ℝ) / 3)) ^ 3 =
      Real.sqrt 3 / 4 := by
    rw [mul_pow, rpow43_cube hb, hb4]
    ring
  have hA0 : 0 ≤ (Real.exp (halfLogThree * (1 / 4)) / Real.sqrt 2) ^ ((4 : ℝ) / 3) := by positivity
  have hB0 : 0 ≤ 3 * ((Real.exp (halfLogThree * (1 / 4)))⁻¹ / Real.sqrt 6) ^ ((4 : ℝ) / 3) := by
    positivity
  have hAB : (Real.exp (halfLogThree * (1 / 4)) / Real.sqrt 2) ^ ((4 : ℝ) / 3) =
      3 * ((Real.exp (halfLogThree * (1 / 4)))⁻¹ / Real.sqrt 6) ^ ((4 : ℝ) / 3) := by
    have hcub := hA3.trans hB3.symm
    exact le_antisymm (le_of_pow_le_pow_left₀ (by norm_num) hB0 hcub.le)
      (le_of_pow_le_pow_left₀ (by norm_num) hA0 hcub.ge)
  have hfour : ∑ j, ‖lam j (1 / 4 + y * I)‖ ^ ((4 : ℝ) / 3) =
      2 * (Real.exp (halfLogThree * (1 / 4)) / Real.sqrt 2) ^ ((4 : ℝ) / 3) := by
    rw [Fin.sum_univ_four, norm_lam_quarter_zero,
      norm_lam_quarter_ne (by decide : (1 : Fin 4) ≠ 0),
      norm_lam_quarter_ne (by decide : (2 : Fin 4) ≠ 0),
      norm_lam_quarter_ne (by decide : (3 : Fin 4) ≠ 0), hAB]
    ring
  have hS : 0 ≤ 2 * (Real.exp (halfLogThree * (1 / 4)) / Real.sqrt 2) ^ ((4 : ℝ) / 3) := by
    positivity
  have hcube : (2 * (Real.exp (halfLogThree * (1 / 4)) / Real.sqrt 2) ^ ((4 : ℝ) / 3)) ^ 3 =
      2 * Real.sqrt 3 := by
    rw [mul_pow, hA3]
    ring
  rw [hsum, hfour]
  exact pow_rpow_three_quarters n hS hcube

theorem kapJ_rpow_sum (n : ℕ) (t : ℝ) :
    ∑ J : Fin n → Fin 4, ‖kapJ J t‖ ^ ((4 : ℝ) / 3) = phi (pval t) ^ n := by
  have hsum : ∑ J : Fin n → Fin 4, ‖kapJ J t‖ ^ ((4 : ℝ) / 3) =
      (∑ j, ‖kap j t‖ ^ ((4 : ℝ) / 3)) ^ n :=
    sum_norm_prod_rpow fun j => kap j t
  have h0 : ‖kap 0 t‖ ^ ((4 : ℝ) / 3) = pval t ^ ((2 : ℝ) / 3) := by
    rw [norm_rpow_eq_normSq, normSq_kap, ite_eq_left rfl]
  have hj : ∀ j : Fin 4, j ≠ 0 →
      ‖kap j t‖ ^ ((4 : ℝ) / 3) = ((1 - pval t) / 3) ^ ((2 : ℝ) / 3) := by
    intro j hj
    rw [norm_rpow_eq_normSq, normSq_kap, ite_eq_right hj]
  rw [hsum, Fin.sum_univ_four, h0, hj 1 (by decide), hj 2 (by decide), hj 3 (by decide)]
  unfold phi
  ring

end

end B0031
