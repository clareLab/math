module

public import B0173.Qubit.ProductRange
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Order.Interval.Set.Infinite

@[expose] public section

namespace B0173

open Finset Matrix Polynomial
open scoped ComplexOrder Kronecker

noncomputable section

def detPolynomial (dY β dX : ℂ) : Polynomial ℂ := C dX * X ^ 2 + C β * X + C dY

theorem detPolynomial_ne_zero {dY β dX : ℂ} (h : dX ≠ 0) : detPolynomial dY β dX ≠ 0 := by
  intro hp
  have h2 := congrArg (fun p : Polynomial ℂ => p.coeff 2) hp
  simp [detPolynomial] at h2
  exact h h2

theorem finite_detPolynomial_roots (dY β dX : ℂ) (h : dX ≠ 0) (sgn : ℂ) (hs : sgn ≠ 0) :
    {t : ℝ | (detPolynomial dY β dX).eval (sgn * (t : ℂ)) = 0}.Finite := by
  have hfin := Polynomial.finite_setOfPred_isRoot (detPolynomial_ne_zero (dY := dY) (β := β) h)
  have hinj : Function.Injective fun t : ℝ => sgn * (t : ℂ) := fun a b hab => by
    have := mul_left_cancel₀ hs hab
    exact_mod_cast this
  exact (hfin.preimage hinj.injOn).subset fun t ht => ht

theorem det_coefficientMatrix_add_smul (y x : Fin 2 × Fin 2 → ℂ) (t : ℂ) :
    (coefficientMatrix (y + t • x)).det =
      (detPolynomial (coefficientMatrix y).det
        (y (0, 0) * x (1, 1) + x (0, 0) * y (1, 1) - y (0, 1) * x (1, 0) - x (0, 1) * y (1, 0))
        (coefficientMatrix x).det).eval t := by
  simp only [det_coefficientMatrix, detPolynomial, eval_add, eval_mul, eval_C, eval_pow, eval_X,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem exists_entangled_pair (y x : Fin 2 × Fin 2 → ℂ) (hx : (coefficientMatrix x).det ≠ 0)
    {r : ℝ} (hr : 0 < r) :
    ∃ t : ℝ, 0 < t ∧ t < r ∧ (coefficientMatrix (y + (t : ℂ) • x)).det ≠ 0 ∧
      (coefficientMatrix (y + (-(t : ℂ)) • x)).det ≠ 0 := by
  set β := y (0, 0) * x (1, 1) + x (0, 0) * y (1, 1) - y (0, 1) * x (1, 0) - x (0, 1) * y (1, 0)
  have h1 := finite_detPolynomial_roots (coefficientMatrix y).det β _ hx 1 one_ne_zero
  have h2 := finite_detPolynomial_roots (coefficientMatrix y).det β _ hx (-1)
    (neg_ne_zero.2 one_ne_zero)
  obtain ⟨t, ht, hnot⟩ := ((Set.Ioo_infinite hr).sdiff (h1.union h2)).nonempty
  refine ⟨t, ht.1, ht.2, ?_, ?_⟩
  · rw [det_coefficientMatrix_add_smul]
    intro h
    exact hnot (Or.inl (by simpa using h))
  · rw [det_coefficientMatrix_add_smul]
    intro h
    exact hnot (Or.inr (by simpa using h))

theorem vecMulVec_add_add_sub (y x : Fin 2 × Fin 2 → ℂ) (t : ℝ) :
    vecMulVec (((1 / Real.sqrt 2 : ℝ) : ℂ) • (y + (t : ℂ) • x))
        (star (((1 / Real.sqrt 2 : ℝ) : ℂ) • (y + (t : ℂ) • x))) +
      vecMulVec (((1 / Real.sqrt 2 : ℝ) : ℂ) • (y + (-(t : ℂ)) • x))
        (star (((1 / Real.sqrt 2 : ℝ) : ℂ) • (y + (-(t : ℂ)) • x))) =
      vecMulVec y (star y) + ((t ^ 2 : ℝ) : ℂ) • vecMulVec x (star x) := by
  have h2 : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, div_mul_div_comm, one_mul,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    push_cast
    ring
  ext a b
  simp only [vecMulVec_apply, Pi.star_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    Matrix.add_apply, Matrix.smul_apply, star_mul', star_add, Complex.star_def,
    Complex.conj_ofReal, map_neg, Complex.ofReal_pow]
  generalize ((1 / Real.sqrt 2 : ℝ) : ℂ) = q at h2 ⊢
  linear_combination (2 * (y a * (starRingEnd ℂ) (y b) +
    (t : ℂ) ^ 2 * (x a * (starRingEnd ℂ) (x b)))) * h2

theorem posSemidef_sub_half {M : TwoQubitMatrix} {x : Fin 2 × Fin 2 → ℂ} {c : ℝ} (hc : 0 < c)
    (h : (M - (c : ℂ) • vecMulVec x (star x)).PosSemidef) :
    (M - ((c / 2 : ℝ) : ℂ) • vecMulVec x (star x)).PosSemidef := by
  have e : M - ((c / 2 : ℝ) : ℂ) • vecMulVec x (star x) =
      (M - (c : ℂ) • vecMulVec x (star x)) + ((c / 2 : ℝ) : ℂ) • vecMulVec x (star x) := by
    push_cast
    rw [sub_add, ← sub_smul]
    congr 2
    ring
  rw [e]
  exact h.add ((posSemidef_vecMulVec_self_star x).smul (Complex.zero_le_real.2 (by positivity)))

theorem eq_sum_vecMulVec_of_posSemidef {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    A = ∑ k, vecMulVec (fun i => ((Real.sqrt (hA.1.eigenvalues k) : ℝ) : ℂ) *
      (hA.1.eigenvectorUnitary : Matrix ι ι ℂ) i k)
      (star fun i => ((Real.sqrt (hA.1.eigenvalues k) : ℝ) : ℂ) *
        (hA.1.eigenvectorUnitary : Matrix ι ι ℂ) i k) := by
  have hspec := eq_diagonal_eigenvalues hA.1
  generalize (hA.1.eigenvectorUnitary : Matrix ι ι ℂ) = U at hspec ⊢
  refine Matrix.ext fun i j => ?_
  rw [Matrix.sum_apply]
  conv_lhs => rw [hspec]
  rw [Matrix.mul_apply]
  refine sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_apply, Finset.sum_eq_single k]
  · have hs := Real.mul_self_sqrt (hA.eigenvalues_nonneg k)
    have hs' : ((Real.sqrt (hA.1.eigenvalues k) : ℝ) : ℂ) *
        ((Real.sqrt (hA.1.eigenvalues k) : ℝ) : ℂ) = ((hA.1.eigenvalues k : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, hs]
    simp only [diagonal_apply_eq, vecMulVec_apply, Pi.star_apply, conjTranspose_apply, star_mul',
      Function.comp_apply, Complex.star_def, Complex.conj_ofReal]
    change U i k * ((hA.1.eigenvalues k : ℝ) : ℂ) * (starRingEnd ℂ) (U j k) = _
    rw [← hs']
    ring
  · intro l _ hl
    rw [diagonal_apply_ne _ hl, mul_zero]
  · simp

theorem det_coefficientMatrix_smul (r : ℂ) (x : Fin 2 × Fin 2 → ℂ) :
    (coefficientMatrix (r • x)).det = r ^ 2 * (coefficientMatrix x).det := by
  simp only [det_coefficientMatrix, Pi.smul_apply, smul_eq_mul]
  ring

theorem exists_entangled_decomposition {M : TwoQubitMatrix} (hM : M.PosSemidef) (hM0 : M ≠ 0)
    (h : ¬ ∃ P B : Matrix (Fin 2) (Fin 2) ℂ, P.PosSemidef ∧ P.rank = 1 ∧ B.PosSemidef ∧
      (M = P ⊗ₖ B ∨ M = B ⊗ₖ P)) :
    ∃ (m : ℕ) (u : Fin m → Fin 2 × Fin 2 → ℂ), (∀ ν, (coefficientMatrix (u ν)).det ≠ 0) ∧
      M = ∑ ν, vecMulVec (u ν) (star (u ν)) := by
  obtain ⟨x, hx, c, hc, hMc⟩ := exists_entangled_of_not_kronecker hM hM0 h
  have hM1 := posSemidef_sub_half hc hMc
  set M1 := M - ((c / 2 : ℝ) : ℂ) • vecMulVec x (star x) with hM1def
  set y : Fin 2 × Fin 2 → Fin 2 × Fin 2 → ℂ := fun k i =>
    ((Real.sqrt (hM1.1.eigenvalues k) : ℝ) : ℂ) * (hM1.1.eigenvectorUnitary : TwoQubitMatrix) i k
    with hy
  have hspec : M1 = ∑ k, vecMulVec (y k) (star (y k)) := eq_sum_vecMulVec_of_posSemidef hM1
  have hr : 0 < Real.sqrt (c / 16) := Real.sqrt_pos.2 (by positivity)
  choose t ht0 htr hdp hdm using fun k => exists_entangled_pair (y k) x hx hr
  have ht2 : ∀ k, t k ^ 2 ≤ c / 16 := fun k => by
    have := pow_le_pow_left₀ (ht0 k).le (htr k).le 2
    rwa [Real.sq_sqrt (by positivity)] at this
  set R := c / 2 - ∑ k, t k ^ 2 with hR
  have hRpos : 0 < R := by
    have h1 : ∑ k, t k ^ 2 ≤ ∑ _k : Fin 2 × Fin 2, c / 16 := sum_le_sum fun k _ => ht2 k
    rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul] at h1
    rw [hR]
    push_cast at h1
    linarith
  set u : Option ((Fin 2 × Fin 2) × Bool) → Fin 2 × Fin 2 → ℂ := fun o =>
    match o with
    | none => ((Real.sqrt R : ℝ) : ℂ) • x
    | some (k, true) => ((1 / Real.sqrt 2 : ℝ) : ℂ) • (y k + (t k : ℂ) • x)
    | some (k, false) => ((1 / Real.sqrt 2 : ℝ) : ℂ) • (y k + (-(t k : ℂ)) • x)
    with hu
  have hdet : ∀ o, (coefficientMatrix (u o)).det ≠ 0 := by
    intro o
    rcases o with _ | ⟨k, _ | _⟩
    · simp only [hu]
      rw [det_coefficientMatrix_smul]
      exact mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hRpos).ne')) hx
    · simp only [hu]
      rw [det_coefficientMatrix_smul]
      exact mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.2 (by positivity))) (hdm k)
    · simp only [hu]
      rw [det_coefficientMatrix_smul]
      exact mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.2 (by positivity))) (hdp k)
  have hsum : M = ∑ o, vecMulVec (u o) (star (u o)) := by
    rw [Fintype.sum_option, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, hu]
    have e1 : ∀ k : Fin 2 × Fin 2,
        vecMulVec (((1 / Real.sqrt 2 : ℝ) : ℂ) • (y k + (t k : ℂ) • x))
          (star (((1 / Real.sqrt 2 : ℝ) : ℂ) • (y k + (t k : ℂ) • x))) +
        vecMulVec (((1 / Real.sqrt 2 : ℝ) : ℂ) • (y k + (-(t k : ℂ)) • x))
          (star (((1 / Real.sqrt 2 : ℝ) : ℂ) • (y k + (-(t k : ℂ)) • x))) =
        vecMulVec (y k) (star (y k)) + ((t k ^ 2 : ℝ) : ℂ) • vecMulVec x (star x) :=
      fun k => vecMulVec_add_add_sub (y k) x (t k)
    simp only [e1, sum_add_distrib, ← hspec, ← sum_smul, ← Complex.ofReal_sum]
    have e2 : vecMulVec (((Real.sqrt R : ℝ) : ℂ) • x) (star (((Real.sqrt R : ℝ) : ℂ) • x)) =
        ((R : ℝ) : ℂ) • vecMulVec x (star x) := by
      rw [star_smul, smul_vecMulVec, vecMulVec_smul, smul_smul, Complex.star_def,
        Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hRpos.le]
    have hR' : ((R : ℝ) : ℂ) + ((∑ k, t k ^ 2 : ℝ) : ℂ) = ((c / 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_add, hR, sub_add_cancel]
    rw [e2, hM1def, ← hR', add_smul]
    abel
  set e := Fintype.equivFin (Option ((Fin 2 × Fin 2) × Bool))
  refine ⟨_, fun ν => u (e.symm ν), fun ν => hdet _, ?_⟩
  rw [hsum]
  exact (Equiv.sum_comp e.symm (fun o => vecMulVec (u o) (star (u o)))).symm

end

end B0173
