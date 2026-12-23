module

public import B0077.Determinant.Permutation
public import B0077.Measurement.Schmidt
public import B0077.Spectral.Uhlmann

@[expose] public section

namespace B0077

open Finset Matrix Equiv
open scoped ComplexOrder

section RankBound

variable {ρ κ : Type*} [Fintype ρ] [DecidableEq ρ] [Fintype κ]

omit [Fintype ρ] [DecidableEq ρ] in
theorem euclideanNorm_sq_col (P : Matrix κ ρ ℂ) (k : ρ) :
    ((euclideanNorm (fun v => P v k) ^ 2 : ℝ) : ℂ) = (Pᴴ * P) k k := by
  rw [euclideanNorm_sq, Matrix.mul_apply]
  push_cast
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [conjTranspose_apply, Complex.star_def, Complex.conj_mul']

theorem norm_sum_star_mul_le (A B : Matrix ρ κ ℂ) {t : ℝ}
    (hB : B * Bᴴ = (t : ℂ) • 1) {R : ℕ} (hA : A.rank ≤ R) :
    ‖∑ u, ∑ v, star (B u v) * A u v‖ ≤ Real.sqrt R * Real.sqrt t * frobeniusNorm A := by
  have hG := isHermitian_mul_conjTranspose_self A
  set U : Matrix ρ ρ ℂ := (hG.eigenvectorUnitary : Matrix ρ ρ ℂ)
  have hUU : Uᴴ * U = 1 := eigenvectorUnitary_conjTranspose_mul hG
  have hUU' : U * Uᴴ = 1 := eigenvectorUnitary_mul_conjTranspose hG
  have hD : Uᴴ * (A * Aᴴ) * U = diagonal fun k => (hG.eigenvalues k : ℂ) :=
    conjTranspose_mul_mul_eigenvectorUnitary hG
  set μ := hG.eigenvalues
  have hμ0 : ∀ k, 0 ≤ μ k := fun k => (posSemidef_self_mul_conjTranspose A).eigenvalues_nonneg k
  set P : Matrix κ ρ ℂ := Aᴴ * U
  set Q : Matrix κ ρ ℂ := Bᴴ * U
  have htr : ∑ u, ∑ v, star (B u v) * A u v = ∑ k, star (fun v => P v k) ⬝ᵥ fun v => Q v k := by
    have h1 : ∑ u, ∑ v, star (B u v) * A u v = (A * Bᴴ).trace := by
      rw [Matrix.trace]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp [Matrix.mul_apply, mul_comm]
    have h2 : (A * Bᴴ).trace = (Pᴴ * Q).trace := by
      have e1 : Pᴴ * Q = (Uᴴ * A) * (Bᴴ * U) := by
        simp only [P, Q, conjTranspose_mul, conjTranspose_conjTranspose]
      rw [e1, trace_mul_comm (Uᴴ * A), show Bᴴ * U * (Uᴴ * A) = Bᴴ * (U * Uᴴ) * A by
        simp only [Matrix.mul_assoc], hUU', Matrix.mul_one, trace_mul_comm A]
    rw [h1, h2, Matrix.trace]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [Matrix.mul_apply, dotProduct]
  have hP : ∀ k, euclideanNorm (fun v => P v k) ^ 2 = μ k := by
    intro k
    have h := euclideanNorm_sq_col P k
    have e : Pᴴ * P = Uᴴ * (A * Aᴴ) * U := by
      simp only [P, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [e, hD, diagonal_apply_eq] at h
    exact_mod_cast h
  have hQ : ∀ k, euclideanNorm (fun v => Q v k) ^ 2 = t := by
    intro k
    have h := euclideanNorm_sq_col Q k
    have e : Qᴴ * Q = Uᴴ * (B * Bᴴ) * U := by
      simp only [Q, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [e, hB, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUU, Matrix.smul_apply,
      one_apply_eq, smul_eq_mul, mul_one] at h
    exact_mod_cast h
  have hPn : ∀ k, euclideanNorm (fun v => P v k) = Real.sqrt (μ k) := fun k => by
    rw [← hP k, Real.sqrt_sq (euclideanNorm_nonneg _)]
  have hQn : ∀ k, euclideanNorm (fun v => Q v k) = Real.sqrt t := fun k => by
    rw [← hQ k, Real.sqrt_sq (euclideanNorm_nonneg _)]
  rw [htr]
  set T := univ.filter fun k => μ k ≠ 0
  have hT : T.card ≤ R := by
    have h := hG.rank_eq_card_non_zero_eigs
    rw [rank_self_mul_conjTranspose, Fintype.card_subtype] at h
    rw [← h]
    exact hA
  have hsum : ∑ k, μ k = frobeniusNorm A ^ 2 := by
    have h := congrArg RCLike.re hG.trace_eq_sum_eigenvalues
    simp only [map_sum, RCLike.ofReal_re] at h
    rw [← h, frobeniusNorm_sq]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply, map_sum]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
    exact RCLike.ofReal_re _
  calc ‖∑ k, star (fun v => P v k) ⬝ᵥ fun v => Q v k‖ ≤
      ∑ k, Real.sqrt (μ k) * Real.sqrt t := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        rw [← hPn, ← hQn]
        exact norm_dotProduct_le _ _
    _ = (∑ k ∈ T, Real.sqrt (μ k)) * Real.sqrt t := by
        rw [← Finset.sum_mul, Finset.sum_filter]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        split_ifs with h
        · rfl
        · rw [not_not.mp h, Real.sqrt_zero]
    _ ≤ (Real.sqrt R * frobeniusNorm A) * Real.sqrt t := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq T (fun _ => (1 : ℝ)) fun k => Real.sqrt (μ k)
        simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
        have hsq : ∑ k ∈ T, Real.sqrt (μ k) ^ 2 ≤ frobeniusNorm A ^ 2 := by
          rw [← hsum]
          calc ∑ k ∈ T, Real.sqrt (μ k) ^ 2 = ∑ k ∈ T, μ k :=
                Finset.sum_congr rfl fun k _ => Real.sq_sqrt (hμ0 k)
            _ ≤ ∑ k, μ k := Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _)
                fun k _ _ => hμ0 k
        have hR' : (T.card : ℝ) ≤ R := by exact_mod_cast hT
        have hfin : (∑ k ∈ T, Real.sqrt (μ k)) ^ 2 ≤ (Real.sqrt R * frobeniusNorm A) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg R)]
          calc (∑ k ∈ T, Real.sqrt (μ k)) ^ 2 ≤ T.card * ∑ k ∈ T, Real.sqrt (μ k) ^ 2 := hcs
            _ ≤ R * frobeniusNorm A ^ 2 := by gcongr
        exact (pow_le_pow_iff_left₀ (Finset.sum_nonneg fun k _ => Real.sqrt_nonneg _)
          (mul_nonneg (Real.sqrt_nonneg _) (frobeniusNorm_nonneg _)) two_ne_zero).mp hfin
    _ = _ := by ring

end RankBound

end B0077
