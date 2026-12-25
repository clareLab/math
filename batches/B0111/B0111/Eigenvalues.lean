module

public import B0111.Statements.Main
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

@[expose] public section

noncomputable section

namespace B0111

open Polynomial Matrix

variable {d : ℕ}

theorem prod_univ_getElem_map (L : List ℂ) :
    ∏ i : Fin L.length, (X - C L[i.1]) = (L.map fun a => X - C a).prod := by
  rw [← Fin.prod_univ_getElem (L.map fun a => X - C a)]
  exact Fintype.prod_equiv (finCongr (by simp)) _ _ fun i => by simp

theorem exists_charpoly_eq_prod (U : Matrix (Fin d) (Fin d) ℂ) :
    ∃ μ : Fin d → ℂ, U.charpoly = ∏ j, (X - C (μ j)) := by
  have hdeg : U.charpoly.natDegree = d := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hcard : Multiset.card U.charpoly.roots = d :=
    (IsAlgClosed.splits U.charpoly).natDegree_eq_card_roots.symm.trans hdeg
  set l := U.charpoly.roots.toList with hl
  have hlen : l.length = d := by rw [hl, Multiset.length_toList, hcard]
  refine ⟨fun j => l.get (Fin.cast hlen.symm j), ?_⟩
  rw [← (finCongr hlen).prod_comp]
  refine (?_ : U.charpoly = (l.map fun a => X - C a).prod).trans (prod_univ_getElem_map l).symm
  rw [← Multiset.prod_coe, ← Multiset.map_coe, hl, Multiset.coe_toList]
  exact (prod_multiset_X_sub_C_of_monic_of_roots_card_eq (Matrix.charpoly_monic U)
    (by rw [hcard, hdeg])).symm

theorem det_one_sub_smul_eq_prod {U : Matrix (Fin d) (Fin d) ℂ} {μ : Fin d → ℂ}
    (hμ : U.charpoly = ∏ j, (X - C (μ j))) (z : ℂ) :
    (1 - z • U).det = ∏ j, (1 - z * μ j) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have h1 : (1 - z • U) = z • (Matrix.scalar (Fin d) z⁻¹ - U) := by
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · simp [mul_sub, mul_inv_cancel₀ hz]
    · simp [Matrix.one_apply_ne hij, hij]
  rw [h1, Matrix.det_smul, ← Matrix.eval_charpoly, hμ, eval_prod, Fintype.card_fin,
    ← Fin.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [eval_sub, eval_X, eval_C]
  rw [mul_sub, mul_inv_cancel₀ hz]

theorem eval_charpolyRev (U : Matrix (Fin d) (Fin d) ℂ) (z : ℂ) :
    U.charpolyRev.eval z = (1 - z • U).det := by
  rw [Matrix.charpolyRev, ← coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · simp [mul_comm z]
  · simp [Matrix.one_apply_ne hij, mul_comm z]

theorem charpolyRev_eq_prod {U : Matrix (Fin d) (Fin d) ℂ} {μ : Fin d → ℂ}
    (hμ : U.charpoly = ∏ j, (X - C (μ j))) :
    U.charpolyRev = ∏ j, (1 - C (μ j) * X) := by
  apply Polynomial.funext
  intro z
  rw [eval_charpolyRev, det_one_sub_smul_eq_prod hμ, eval_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X]
  ring

theorem dotProduct_star_ne_zero_of_ne_zero {v : Fin d → ℂ} (hv : v ≠ 0) : star v ⬝ᵥ v ≠ 0 := by
  intro h
  apply hv
  have hre : ∑ i, Complex.normSq (v i) = 0 := by
    have h' := congrArg Complex.re h
    simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.mul_re, Complex.star_def,
      Complex.conj_re, Complex.conj_im, Complex.zero_re] at h'
    rw [← h']
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.normSq_apply]
    ring
  funext i
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Complex.normSq_nonneg (v i)).mp hre i
    (Finset.mem_univ _)
  simpa using Complex.normSq_eq_zero.mp h0

theorem norm_eq_one_of_charpoly_eq_prod {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) {μ : Fin d → ℂ}
    (hμ : U.charpoly = ∏ j, (X - C (μ j))) (j : Fin d) : ‖μ j‖ = 1 := by
  have h0 : (Matrix.scalar (Fin d) (μ j) - U).det = 0 := by
    rw [← Matrix.eval_charpoly, hμ, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  have hUv : U *ᵥ v = μ j • v := by
    rw [sub_mulVec, sub_eq_zero] at hv0
    rw [← hv0]
    funext i
    simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
  have hstar : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have key : star (U *ᵥ v) ⬝ᵥ (U *ᵥ v) = star v ⬝ᵥ v := by
    rw [Matrix.star_mulVec, ← dotProduct_mulVec, mulVec_mulVec,
      ← Matrix.star_eq_conjTranspose, hstar, one_mulVec]
  rw [hUv, star_smul, smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul] at key
  have hne := dotProduct_star_ne_zero_of_ne_zero hv
  have h1 : star (μ j) * μ j = 1 := by
    have := mul_right_cancel₀ hne (key.trans (one_mul _).symm)
    exact this
  have h2 : ((‖μ j‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← h1, Complex.star_def, Complex.conj_mul']
    norm_cast
  have h3 : ‖μ j‖ ^ 2 = 1 := by exact_mod_cast h2
  nlinarith [norm_nonneg (μ j)]

def matrixEigenvalues (M : ℕ → Matrix (Fin d) (Fin d) ℂ) (p : ℕ) : Fin d → ℂ :=
  (exists_charpoly_eq_prod (M p)).choose

theorem charpoly_eq_prod_eigenvalues (M : ℕ → Matrix (Fin d) (Fin d) ℂ) (p : ℕ) :
    (M p).charpoly = ∏ j, (X - C (matrixEigenvalues M p j)) :=
  (exists_charpoly_eq_prod (M p)).choose_spec

end B0111
