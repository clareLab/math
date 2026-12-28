module

public import B0173.Qubit.ProductVector
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef

@[expose] public section

namespace B0173

open Finset Matrix Function
open scoped ComplexOrder Kronecker

noncomputable section

variable {n : ℕ}

theorem pairUpdate_eq_pairUpdate_iff (c c' : Fin n → Fin 2) (i j : Fin n) :
    pairUpdate c i j 0 0 = pairUpdate c' i j 0 0 ↔ ∀ k, k ≠ i → k ≠ j → c k = c' k := by
  constructor
  · intro h k hki hkj
    have h1 := congrFun h k
    rwa [pairUpdate_apply_of_ne c hki hkj, pairUpdate_apply_of_ne c' hki hkj] at h1
  · intro h
    funext k
    by_cases hkj : k = j
    · rw [hkj, pairUpdate_apply_right, pairUpdate_apply_right]
    · by_cases hki : k = i
      · rw [hki] at hkj ⊢
        simp only [pairUpdate, update_of_ne hkj, update_self]
      · rw [pairUpdate_apply_of_ne c hki hkj, pairUpdate_apply_of_ne c' hki hkj, h k hki hkj]

theorem pairOperator_eq_submatrix (M : TwoQubitMatrix) (i j : Fin n) :
    pairOperator M i j =
      (M ⊗ₖ (1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)).submatrix
        (fun c => ((c i, c j), pairUpdate c i j 0 0))
        (fun c => ((c i, c j), pairUpdate c i j 0 0)) := by
  funext c c'
  simp only [pairOperator, submatrix_apply, kronecker_apply, Matrix.one_apply]
  by_cases h : ∀ k, k ≠ i → k ≠ j → c k = c' k
  · rw [ite_eq_left h, ite_eq_left ((pairUpdate_eq_pairUpdate_iff c c' i j).2 h), mul_one]
  · rw [ite_eq_right h,
      ite_eq_right (fun h' => h ((pairUpdate_eq_pairUpdate_iff c c' i j).1 h')), mul_zero]

theorem posSemidef_pairOperator {M : TwoQubitMatrix} (hM : M.PosSemidef) (i j : Fin n) :
    (pairOperator M i j).PosSemidef := by
  rw [pairOperator_eq_submatrix]
  exact (hM.kronecker PosSemidef.one).submatrix _

theorem posSemidef_hamiltonian {M : TwoQubitMatrix} (hM : M.PosSemidef)
    {w : Matrix (Fin n) (Fin n) ℝ} (hw : ∀ i j, 0 ≤ w i j) : (hamiltonian M w).PosSemidef := by
  unfold hamiltonian
  refine posSemidef_sum _ fun i _ => posSemidef_sum _ fun j _ => ?_
  split_ifs
  · exact (posSemidef_pairOperator hM i j).smul (Complex.zero_le_real.2 (hw i j))
  · exact PosSemidef.zero

theorem dotProduct_mulVec_hamiltonian (M : TwoQubitMatrix) (w : Matrix (Fin n) (Fin n) ℝ)
    (ψ : (Fin n → Fin 2) → ℂ) :
    star ψ ⬝ᵥ (hamiltonian M w *ᵥ ψ) =
      ∑ i, ∑ j, if i ≠ j then (w i j : ℂ) * (star ψ ⬝ᵥ (pairOperator M i j *ᵥ ψ)) else 0 := by
  unfold hamiltonian
  rw [sum_mulVec, dotProduct_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_mulVec, dotProduct_sum]
  refine sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
  · rw [zero_mulVec, dotProduct_zero]

theorem dotProduct_mulVec_pairOperator_kronecker (P B : Matrix (Fin 2) (Fin 2) ℂ)
    (φ : Fin n → Fin 2 → ℂ) (hφ : ∀ x, star (φ x) ⬝ᵥ φ x = 1) {i j : Fin n} (hij : i ≠ j) :
    star (productVector φ) ⬝ᵥ (pairOperator (P ⊗ₖ B) i j *ᵥ productVector φ) =
      (star (φ i) ⬝ᵥ (P *ᵥ φ i)) * (star (φ j) ⬝ᵥ (B *ᵥ φ j)) := by
  rw [quadraticForm_pairOperator_productVector _ φ hij]
  have h1 : ∏ x ∈ (univ.erase i).erase j, ∑ t, star (φ x t) * φ x t = 1 :=
    Finset.prod_eq_one fun x _ => hφ x
  have h2 : ∀ a b, ∑ a', ∑ b', (P ⊗ₖ B) (a, b) (a', b') * (φ i a' * φ j b') =
      (∑ a', P a a' * φ i a') * ∑ b', B b b' * φ j b' := by
    intro a b
    rw [Finset.sum_mul_sum]
    refine sum_congr rfl fun a' _ => sum_congr rfl fun b' _ => ?_
    rw [kronecker_apply]
    ring
  rw [h1, mul_one]
  simp only [h2]
  simp only [dotProduct, mulVec, Pi.star_apply]
  rw [Finset.sum_mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [star_mul']
  ring

theorem eigenvectorBasis_unit {m : Type} [Fintype m] [DecidableEq m] {A : Matrix m m ℂ}
    (hA : A.IsHermitian) (k : m) :
    star (⇑(hA.eigenvectorBasis k) : m → ℂ) ⬝ᵥ (⇑(hA.eigenvectorBasis k) : m → ℂ) = 1 := by
  rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K,
    hA.eigenvectorBasis.orthonormal.1 k]
  simp

theorem mulVec_eigenvectorBasis_eq_smul {m : Type} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℂ} (hA : A.IsHermitian) (k : m) :
    A *ᵥ (⇑(hA.eigenvectorBasis k) : m → ℂ) =
      ((hA.eigenvalues k : ℝ) : ℂ) • (⇑(hA.eigenvectorBasis k) : m → ℂ) := by
  rw [hA.mulVec_eigenvectorBasis k]
  funext t
  simp [Complex.real_smul]

theorem exists_unit_vectors_of_rank_eq_one {P : Matrix (Fin 2) (Fin 2) ℂ} (hP : P.PosSemidef)
    (hr : P.rank = 1) :
    ∃ (p q : Fin 2 → ℂ) (μ : ℝ), 0 < μ ∧ star p ⬝ᵥ p = 1 ∧ star q ⬝ᵥ q = 1 ∧
      P *ᵥ p = (μ : ℂ) • p ∧ P *ᵥ q = 0 := by
  rw [hP.1.rank_eq_card_non_zero_eigs, Fintype.card_eq_one_iff] at hr
  obtain ⟨⟨k, hk⟩, hu⟩ := hr
  have hk2 : ∀ k : Fin 2, ∃ k' : Fin 2, k' ≠ k := by decide
  obtain ⟨k', hk'⟩ := hk2 k
  have h0 : hP.1.eigenvalues k' = 0 := by
    by_contra h
    exact hk' (congrArg Subtype.val (hu ⟨k', h⟩))
  refine ⟨_, _, hP.1.eigenvalues k, lt_of_le_of_ne (hP.eigenvalues_nonneg k) (Ne.symm hk),
    eigenvectorBasis_unit hP.1 k, eigenvectorBasis_unit hP.1 k',
    mulVec_eigenvectorBasis_eq_smul hP.1 k, ?_⟩
  rw [mulVec_eigenvectorBasis_eq_smul hP.1 k', h0]
  simp

theorem dotProduct_mulVec_of_eq_smul {m : Type} [Fintype m] {A : Matrix m m ℂ} {v : m → ℂ}
    {μ : ℂ} (hv : star v ⬝ᵥ v = 1) (h : A *ᵥ v = μ • v) : star v ⬝ᵥ (A *ᵥ v) = μ := by
  rw [h, dotProduct_smul, hv, smul_eq_mul, mul_one]

end

end B0173
