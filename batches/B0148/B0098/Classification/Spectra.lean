module

public import B0098.Classification.Basic
public import B0031.Products

@[expose] public section

namespace B0098

open Matrix Statements Complex B0031 B0031.Statements

theorem vvec_orthonormal (j k : Fin 4) :
    star (vvec j) ⬝ᵥ vvec k = if j = k then 1 else 0 := by
  have h0 : vvec 0 = uvec 0 := funext fun p => by simp [vvec]
  have h1 : vvec 1 = uvec 2 := funext fun p => by simp [vvec]
  have h2 : vvec 2 = uvec 1 := funext fun p => by simp [vvec]
  have h3 : vvec 3 = -uvec 3 := funext fun p => by simp [vvec]
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by
    revert j
    decide
  have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
    revert k
    decide
  rcases hj with rfl | rfl | rfl | rfl <;> rcases hk with rfl | rfl | rfl | rfl <;>
    simp [h0, h1, h2, h3, uvec_orthonormal]

theorem vJ_orthonormal {n : ℕ} (J K : Fin n → Fin 4) :
    star (vJ J) ⬝ᵥ vJ K = if J = K then 1 else 0 := by
  calc star (vJ J) ⬝ᵥ vJ K
      = ∑ γ : Fin n → Pair, ∏ i, star (vvec (J i) (γ i)) * vvec (K i) (γ i) := by
        show ∑ γ : Fin n → Pair, star (∏ i, vvec (J i) (γ i)) * ∏ i, vvec (K i) (γ i) = _
        refine Finset.sum_congr rfl fun γ _ => ?_
        rw [star_prod, Finset.prod_mul_distrib]
      _ = ∏ i, ∑ p, star (vvec (J i) p) * vvec (K i) p :=
        (Fintype.prod_sum fun i p => star (vvec (J i) p) * vvec (K i) p).symm
      _ = ∏ i, if J i = K i then (1 : ℂ) else 0 :=
        Finset.prod_congr rfl fun i _ => vvec_orthonormal (J i) (K i)
      _ = if J = K then 1 else 0 := by
        by_cases h : J = K
        · rw [ite_eq_left h]
          exact Finset.prod_eq_one fun i _ => ite_eq_left (congrFun h i)
        · rw [ite_eq_right h]
          obtain ⟨i, hi⟩ := Function.ne_iff.mp h
          exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

theorem sum_mul_star_sum_of_orthonormal {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (x y : β → ℂ) (v : β → α → ℂ)
    (hv : ∀ J K, ∑ c, v J c * star (v K c) = if J = K then 1 else 0) :
    ∑ c, (∑ J, x J * v J c) * star (∑ K, y K * v K c) = ∑ J, x J * star (y J) := by
  calc ∑ c, (∑ J, x J * v J c) * star (∑ K, y K * v K c)
      = ∑ c, ∑ J, ∑ K, x J * star (y K) * (v J c * star (v K c)) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [star_sum, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun K _ => ?_
        rw [star_mul']
        ring
    _ = ∑ J, ∑ K, x J * star (y K) * ∑ c, (v J c * star (v K c)) := by
        simp only [Finset.mul_sum]
        exact Finset.sum_comm.trans (Finset.sum_congr rfl fun J _ => Finset.sum_comm)
    _ = ∑ J, x J * star (y J) := by
        refine Finset.sum_congr rfl fun J _ => ?_
        simp only [hv, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem vJ_mul_star_sum {n : ℕ} (J K : Fin n → Fin 4) :
    ∑ c, vJ J c * star (vJ K c) = if J = K then 1 else 0 := by
  have h := vJ_orthonormal K J
  have e : ∑ c, vJ J c * star (vJ K c) = star (vJ K) ⬝ᵥ vJ J :=
    Finset.sum_congr rfl fun c _ => mul_comm _ _
  rw [e, h]
  by_cases hJK : J = K
  · rw [ite_eq_left hJK.symm, ite_eq_left hJK]
  · rw [ite_eq_right (Ne.symm hJK), ite_eq_right hJK]

theorem norm_lam_zero_sq (j : Fin 4) :
    ‖lam j 0‖ ^ 2 = if j = 0 then 1 / 2 else 1 / 6 := by
  rw [norm_lam]
  split_ifs <;> norm_num [div_pow, Real.sq_sqrt]

theorem lam_mul_star_lam (j : Fin 4) :
    lam j 0 * star (lam j 0) = ((if j = 0 then (1 / 2 : ℝ) else 1 / 6 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_lam_zero_sq]

theorem kap_mul_star_kap (j : Fin 4) :
    kap j 0 * star (kap j 0) = ((if j = 0 then (1 / 2 : ℝ) else 1 / 6 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, normSq_kap, show pval 0 = 1 / 2 by simp [pval]]
  split_ifs <;> norm_num

theorem lamJ_mul_star_lamJ {n : ℕ} (J : Fin n → Fin 4) :
    lamJ J 0 * star (lamJ J 0) =
      ((∏ i, (if J i = 0 then (1 / 2 : ℝ) else 1 / 6) : ℝ) : ℂ) := by
  rw [lamJ, star_prod, ← Finset.prod_mul_distrib, Complex.ofReal_prod]
  exact Finset.prod_congr rfl fun i _ => lam_mul_star_lam (J i)

theorem kapJ_mul_star_kapJ {n : ℕ} (J : Fin n → Fin 4) :
    kapJ J 0 * star (kapJ J 0) =
      ((∏ i, (if J i = 0 then (1 / 2 : ℝ) else 1 / 6) : ℝ) : ℂ) := by
  rw [kapJ, star_prod, ← Finset.prod_mul_distrib, Complex.ofReal_prod]
  exact Finset.prod_congr rfl fun i _ => kap_mul_star_kap (J i)

theorem pairMarginal_cutAB_rhoPow (n : ℕ) :
    pairMarginal cutAB (rhoPow n) =
      ∑ J : Fin n → Fin 4, ((∏ i, (if J i = 0 then (1 / 2 : ℝ) else 1 / 6) : ℝ) : ℂ) •
        vecMulVec (uJ J) (star (uJ J)) := by
  ext a a'
  have hs : ∀ a c : Fin n → Pair, statePow n (fun i => cutAB (a i) (c i)) =
      ∑ J, lamJ J 0 * uJ J a * vJ J c := fun a c => by rw [← dvecPow_zero, dvecPow_cutAB]
  simp only [pairMarginal, B0031.Statements.marginal, rhoPow, vecMulVec_apply, Pi.star_apply, hs,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [sum_mul_star_sum_of_orthonormal (fun J => lamJ J 0 * uJ J a)
    (fun J => lamJ J 0 * uJ J a') (fun J => vJ J) vJ_mul_star_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [star_mul', show lamJ J 0 * uJ J a * (star (lamJ J 0) * star (uJ J a')) =
    (lamJ J 0 * star (lamJ J 0)) * (uJ J a * star (uJ J a')) by ring, lamJ_mul_star_lamJ]

theorem pairMarginal_cutAC_rhoPow (n : ℕ) :
    pairMarginal cutAC (rhoPow n) =
      ∑ J : Fin n → Fin 4, ((∏ i, (if J i = 0 then (1 / 2 : ℝ) else 1 / 6) : ℝ) : ℂ) •
        vecMulVec (uJ J) (star (uJ J)) := by
  ext a a'
  have h0 : ((0 : ℝ) : ℂ) * I = 0 := by simp
  have hs : ∀ a c : Fin n → Pair, statePow n (fun i => cutAC (a i) (c i)) =
      ∑ J, kapJ J 0 * uJ J a * vJ J c := fun a c => by
    rw [← dvecPow_zero, ← h0, dvecPow_cutAC]
  simp only [pairMarginal, B0031.Statements.marginal, rhoPow, vecMulVec_apply, Pi.star_apply, hs,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [sum_mul_star_sum_of_orthonormal (fun J => kapJ J 0 * uJ J a)
    (fun J => kapJ J 0 * uJ J a') (fun J => vJ J) vJ_mul_star_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [star_mul', show kapJ J 0 * uJ J a * (star (kapJ J 0) * star (uJ J a')) =
    (kapJ J 0 * star (kapJ J 0)) * (uJ J a * star (uJ J a')) by ring, kapJ_mul_star_kapJ]

theorem marginal_spectra : MarginalSpectra := fun n =>
  ⟨uJ_orthonormal, pairMarginal_cutAB_rhoPow n, pairMarginal_cutAC_rhoPow n⟩

end B0098
