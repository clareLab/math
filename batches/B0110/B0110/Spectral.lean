module

public import B0110.Statements.Main
public import B0042.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

@[expose] public section

namespace B0110

open Matrix B0042 B0042.Statements Statements
open scoped ComplexOrder

noncomputable section

section Eigenbasis

variable {T ι : Type} [Fintype T] [DecidableEq T] [Fintype ι] [DecidableEq ι]

structure IsOrthonormalEigenbasis (A : Matrix T T ℂ) (b : ι → T → ℂ) (μ : ι → ℝ) : Prop where
  orth : ∀ j k, star (b j) ⬝ᵥ b k = if j = k then 1 else 0
  compl : ∀ u u', ∑ j, b j u * star (b j u') = if u = u' then 1 else 0
  eigen : ∀ j, A *ᵥ b j = (μ j : ℂ) • b j

theorem eigenvalues_of_isHermitian {A : Matrix T T ℂ} (hA : A.IsHermitian) :
    eigenvalues A = hA.eigenvalues := by
  simp only [eigenvalues, hA, ↓reduceDIte]

theorem matrixFunction_of_isHermitian (f : ℝ → ℂ) {A : Matrix T T ℂ} (hA : A.IsHermitian) :
    matrixFunction f A = ∑ j, f (hA.eigenvalues j) •
      vecMulVec ⇑(hA.eigenvectorBasis j) (star ⇑(hA.eigenvectorBasis j)) := by
  simp only [matrixFunction, hA, ↓reduceDIte]

theorem matrixFunction_of_not_isHermitian (f : ℝ → ℂ) {A : Matrix T T ℂ}
    (hA : ¬ A.IsHermitian) : matrixFunction f A = 0 := by
  simp only [matrixFunction, hA, ↓reduceDIte]

theorem isOrthonormalEigenbasis_eigenvectorBasis {A : Matrix T T ℂ} (hA : A.IsHermitian) :
    IsOrthonormalEigenbasis A (fun j => ⇑(hA.eigenvectorBasis j)) hA.eigenvalues where
  orth := (isONB_eigenvectorBasis hA).orth
  compl := (isONB_eigenvectorBasis hA).compl
  eigen j := by
    rw [hA.mulVec_eigenvectorBasis j]
    funext u
    rw [Pi.smul_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul]

omit [DecidableEq T] [DecidableEq ι] in
theorem mulVec_sum_smul_vecMulVec (c : ι → ℂ) (a : ι → T → ℂ) (v : T → ℂ) :
    (∑ j, c j • vecMulVec (a j) (star (a j))) *ᵥ v = ∑ j, (c j * (star (a j) ⬝ᵥ v)) • a j := by
  funext u
  simp only [mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply,
    Finset.sum_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun w _ => by ring

omit [DecidableEq ι] in
theorem eq_sum_vecMulVec_mulVec (M : Matrix T T ℂ) {b : ι → T → ℂ}
    (hb : ∀ u u', ∑ j, b j u * star (b j u') = if u = u' then 1 else 0) :
    M = ∑ j, vecMulVec (M *ᵥ b j) (star (b j)) := by
  ext u u'
  have h : ∀ w, ∑ j, M u w * b j w * star (b j u') = M u w * if w = u' then 1 else 0 := by
    intro w
    rw [← hb w u', Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  calc M u u' = ∑ w, M u w * if w = u' then 1 else 0 := by simp
    _ = ∑ w, ∑ j, M u w * b j w * star (b j u') := Finset.sum_congr rfl fun w _ => (h w).symm
    _ = ∑ j, ∑ w, M u w * b j w * star (b j u') := Finset.sum_comm
    _ = (∑ j, vecMulVec (M *ᵥ b j) (star (b j))) u u' := by
        rw [Matrix.sum_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [vecMulVec_apply, mulVec, dotProduct, Finset.sum_mul, Pi.star_apply]

omit [DecidableEq ι] in
theorem eq_sum_of_mulVec_eq {M : Matrix T T ℂ} {b : ι → T → ℂ} {c : ι → ℂ}
    (hb : ∀ u u', ∑ j, b j u * star (b j u') = if u = u' then 1 else 0)
    (hM : ∀ j, M *ᵥ b j = c j • b j) :
    M = ∑ j, c j • vecMulVec (b j) (star (b j)) := by
  rw [eq_sum_vecMulVec_mulVec M hb]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hM j, smul_vecMulVec]

omit [DecidableEq T] in
theorem star_dotProduct_mulVec_of_isHermitian {A : Matrix T T ℂ} (hA : A.IsHermitian)
    (x y : T → ℂ) : star x ⬝ᵥ (A *ᵥ y) = star (A *ᵥ x) ⬝ᵥ y := by
  rw [dotProduct_mulVec, star_mulVec, hA.eq]

omit [DecidableEq ι] in
theorem sum_dotProduct_smul {b : ι → T → ℂ}
    (hb : ∀ u u', ∑ j, b j u * star (b j u') = if u = u' then 1 else 0) (v : T → ℂ) :
    ∑ j, (star (b j) ⬝ᵥ v) • b j = v := by
  funext u
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dotProduct, Pi.star_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  calc ∑ w, ∑ j, star (b j w) * v w * b j u = ∑ w, v w * if u = w then 1 else 0 := by
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [← hb u w, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ = v u := by simp

theorem matrixFunction_mulVec (f : ℝ → ℂ) {A : Matrix T T ℂ} (hA : A.IsHermitian)
    {b : ι → T → ℂ} {μ : ι → ℝ} (hb : IsOrthonormalEigenbasis A b μ) (k : ι) :
    matrixFunction f A *ᵥ b k = f (μ k) • b k := by
  have he := isOrthonormalEigenbasis_eigenvectorBasis hA
  rw [matrixFunction_of_isHermitian f hA, mulVec_sum_smul_vecMulVec]
  have hkey : ∀ j, f (hA.eigenvalues j) * (star ⇑(hA.eigenvectorBasis j) ⬝ᵥ b k) =
      f (μ k) * (star ⇑(hA.eigenvectorBasis j) ⬝ᵥ b k) := by
    intro j
    have h1 : star ⇑(hA.eigenvectorBasis j) ⬝ᵥ (A *ᵥ b k) =
        (μ k : ℂ) * (star ⇑(hA.eigenvectorBasis j) ⬝ᵥ b k) := by
      rw [hb.eigen k, dotProduct_smul, smul_eq_mul]
    have h2 : star ⇑(hA.eigenvectorBasis j) ⬝ᵥ (A *ᵥ b k) =
        (hA.eigenvalues j : ℂ) * (star ⇑(hA.eigenvectorBasis j) ⬝ᵥ b k) := by
      rw [star_dotProduct_mulVec_of_isHermitian hA, he.eigen j, star_smul, smul_dotProduct,
        smul_eq_mul]
      congr 1
      exact Complex.conj_ofReal _
    by_cases hjk : hA.eigenvalues j = μ k
    · rw [hjk]
    · have h3 : ((hA.eigenvalues j : ℂ) - μ k) * (star ⇑(hA.eigenvectorBasis j) ⬝ᵥ b k) = 0 := by
        rw [sub_mul, ← h2, ← h1, sub_self]
      have h4 : (hA.eigenvalues j : ℂ) - μ k ≠ 0 := by
        rw [sub_ne_zero]
        exact_mod_cast hjk
      rw [(mul_eq_zero.1 h3).resolve_left h4, mul_zero, mul_zero]
  calc ∑ j, (f (hA.eigenvalues j) * (star ⇑(hA.eigenvectorBasis j) ⬝ᵥ b k)) •
        ⇑(hA.eigenvectorBasis j)
      = f (μ k) • ∑ j, (star ⇑(hA.eigenvectorBasis j) ⬝ᵥ b k) • ⇑(hA.eigenvectorBasis j) := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hkey j, smul_smul]
    _ = f (μ k) • b k := by rw [sum_dotProduct_smul he.compl]

theorem matrixFunction_eq_of_eigenbasis (f : ℝ → ℂ) {A : Matrix T T ℂ} (hA : A.IsHermitian)
    {b : ι → T → ℂ} {μ : ι → ℝ} (hb : IsOrthonormalEigenbasis A b μ) :
    matrixFunction f A = ∑ k, f (μ k) • vecMulVec (b k) (star (b k)) :=
  eq_sum_of_mulVec_eq hb.compl (matrixFunction_mulVec f hA hb)

theorem eq_sum_eigen {A : Matrix T T ℂ} {b : ι → T → ℂ} {μ : ι → ℝ}
    (hb : IsOrthonormalEigenbasis A b μ) :
    A = ∑ k, (μ k : ℂ) • vecMulVec (b k) (star (b k)) :=
  eq_sum_of_mulVec_eq hb.compl hb.eigen

theorem matrixFunction_ofReal {A : Matrix T T ℂ} (hA : A.IsHermitian) :
    matrixFunction (fun x => (x : ℂ)) A = A := by
  have he := isOrthonormalEigenbasis_eigenvectorBasis hA
  rw [matrixFunction_eq_of_eigenbasis _ hA he]
  exact (eq_sum_eigen he).symm

theorem matrixFunction_congr {f g : ℝ → ℂ} {A : Matrix T T ℂ}
    (h : ∀ j, f (eigenvalues A j) = g (eigenvalues A j)) :
    matrixFunction f A = matrixFunction g A := by
  by_cases hA : A.IsHermitian
  · rw [matrixFunction_of_isHermitian f hA, matrixFunction_of_isHermitian g hA]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := h j
    rw [eigenvalues_of_isHermitian hA] at this
    rw [this]
  · rw [matrixFunction_of_not_isHermitian f hA, matrixFunction_of_not_isHermitian g hA]

theorem matrixFunction_mul (f g : ℝ → ℂ) {A : Matrix T T ℂ} (hA : A.IsHermitian) :
    matrixFunction f A * matrixFunction g A = matrixFunction (fun x => f x * g x) A := by
  have he := isOrthonormalEigenbasis_eigenvectorBasis hA
  rw [matrixFunction_eq_of_eigenbasis (fun x => f x * g x) hA he]
  refine eq_sum_of_mulVec_eq he.compl fun k => ?_
  rw [← mulVec_mulVec, matrixFunction_mulVec g hA he, mulVec_smul,
    matrixFunction_mulVec f hA he, smul_smul, mul_comm]

omit [Fintype T] [DecidableEq T] [DecidableEq ι] in
theorem sum_smul_vecMulVec_conjTranspose (c : ι → ℂ) (a : ι → T → ℂ) :
    (∑ j, c j • vecMulVec (a j) (star (a j)))ᴴ =
      ∑ j, star (c j) • vecMulVec (a j) (star (a j)) := by
  rw [conjTranspose_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [conjTranspose_smul, conjTranspose_vecMulVec, star_star]

theorem isHermitian_matrixFunction_ofReal (f : ℝ → ℝ) (A : Matrix T T ℂ) :
    (matrixFunction (fun x => (f x : ℂ)) A).IsHermitian := by
  by_cases hA : A.IsHermitian
  · rw [matrixFunction_of_isHermitian _ hA]
    unfold IsHermitian
    rw [sum_smul_vecMulVec_conjTranspose]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, Complex.conj_ofReal]
  · rw [matrixFunction_of_not_isHermitian _ hA]
    exact isHermitian_zero

omit [DecidableEq T] [DecidableEq ι] in
theorem star_dotProduct_sum_smul_vecMulVec (c : ι → ℂ) (a : ι → T → ℂ) (x : T → ℂ) :
    star x ⬝ᵥ ((∑ j, c j • vecMulVec (a j) (star (a j))) *ᵥ x) =
      ∑ j, c j * ((‖star (a j) ⬝ᵥ x‖ ^ 2 : ℝ) : ℂ) := by
  rw [mulVec_sum_smul_vecMulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hc : star x ⬝ᵥ a j = star (star (a j) ⬝ᵥ x) := by
    rw [← star_dotProduct_star, star_star]
  rw [dotProduct_smul, smul_eq_mul, mul_assoc, hc]
  congr 1
  exact (Complex.mul_conj _).trans (by rw [Complex.normSq_eq_norm_sq])

theorem posSemidef_matrixFunction (f : ℝ → ℝ) (hf : ∀ x, 0 ≤ f x) (A : Matrix T T ℂ) :
    (matrixFunction (fun x => (f x : ℂ)) A).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_matrixFunction_ofReal f A) ?_
  intro x
  by_cases hA : A.IsHermitian
  · rw [matrixFunction_of_isHermitian _ hA, star_dotProduct_sum_smul_vecMulVec]
    refine Finset.sum_nonneg fun j _ => ?_
    rw [← Complex.ofReal_mul]
    exact Complex.zero_le_real.2 (mul_nonneg (hf _) (sq_nonneg _))
  · rw [matrixFunction_of_not_isHermitian _ hA, zero_mulVec, dotProduct_zero]

omit [DecidableEq T] [Fintype ι] in
theorem trace_vecMulVec_star_of_orth {b : ι → T → ℂ}
    (hb : ∀ j k, star (b j) ⬝ᵥ b k = if j = k then 1 else 0) (j : ι) :
    (vecMulVec (b j) (star (b j))).trace = 1 := by
  rw [trace_vecMulVec, dotProduct_comm, hb j j]; simp

theorem trace_matrixFunction (f : ℝ → ℂ) {A : Matrix T T ℂ} (hA : A.IsHermitian) :
    (matrixFunction f A).trace = ∑ j, f (eigenvalues A j) := by
  rw [matrixFunction_of_isHermitian f hA, trace_sum, eigenvalues_of_isHermitian hA]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [trace_smul, trace_vecMulVec_star_of_orth (isONB_eigenvectorBasis hA).orth, smul_eq_mul,
    mul_one]

theorem eigenvalues_nonneg_of_posSemidef {A : Matrix T T ℂ} (hA : A.PosSemidef) (j : T) :
    0 ≤ eigenvalues A j := by
  rw [eigenvalues_of_isHermitian hA.isHermitian]
  exact hA.eigenvalues_nonneg j

theorem matrixSqrt_mul_self {A : Matrix T T ℂ} (hA : A.PosSemidef) :
    matrixSqrt A * matrixSqrt A = A := by
  unfold matrixSqrt
  rw [matrixFunction_mul _ _ hA.isHermitian]
  conv_rhs => rw [← matrixFunction_ofReal hA.isHermitian]
  refine matrixFunction_congr fun j => ?_
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (eigenvalues_nonneg_of_posSemidef hA j)]

theorem posSemidef_matrixSqrt (A : Matrix T T ℂ) : (matrixSqrt A).PosSemidef :=
  posSemidef_matrixFunction Real.sqrt Real.sqrt_nonneg A

theorem isHermitian_matrixSqrt (A : Matrix T T ℂ) : (matrixSqrt A).IsHermitian :=
  (posSemidef_matrixSqrt A).isHermitian

end Eigenbasis

section Reindex

variable {T T' : Type} [Fintype T] [DecidableEq T] [Fintype T'] [DecidableEq T']

theorem isOrthonormalEigenbasis_submatrix {A : Matrix T T ℂ} {ι : Type} [Fintype ι]
    [DecidableEq ι] {b : ι → T → ℂ} {μ : ι → ℝ} (hb : IsOrthonormalEigenbasis A b μ)
    (e : T' ≃ T) : IsOrthonormalEigenbasis (A.submatrix e e) (fun j u => b j (e u)) μ where
  orth j k := by
    rw [← hb.orth j k]
    exact Equiv.sum_comp e fun w => star (b j) w * b k w
  compl u u' := by
    rw [hb.compl (e u) (e u')]
    exact if_congr e.apply_eq_iff_eq rfl rfl
  eigen j := by
    funext u
    have h := congrFun (hb.eigen j) (e u)
    simp only [mulVec, dotProduct, submatrix_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
    rw [← h]
    exact Equiv.sum_comp e fun w => A (e u) w * b j w

theorem matrixFunction_submatrix (f : ℝ → ℂ) (A : Matrix T T ℂ) (e : T' ≃ T) :
    matrixFunction f (A.submatrix e e) = (matrixFunction f A).submatrix e e := by
  by_cases hA : A.IsHermitian
  · have he := isOrthonormalEigenbasis_eigenvectorBasis hA
    have hA' : (A.submatrix e e).IsHermitian := hA.submatrix e
    rw [matrixFunction_eq_of_eigenbasis f hA' (isOrthonormalEigenbasis_submatrix he e),
      matrixFunction_eq_of_eigenbasis f hA he]
    ext u u'
    simp only [Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, submatrix_apply,
      Pi.star_apply]
  · have hA' : ¬ (A.submatrix e e).IsHermitian := fun h => by
      have h2 := h.submatrix e.symm
      rw [submatrix_submatrix, e.self_comp_symm, submatrix_id_id] at h2
      exact hA h2
    rw [matrixFunction_of_not_isHermitian f hA, matrixFunction_of_not_isHermitian f hA']
    rfl

theorem map_eigenvalues_eq_of_charpoly_eq {A : Matrix T T ℂ} {B : Matrix T' T' ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (h : A.charpoly = B.charpoly) :
    Multiset.map (eigenvalues A) Finset.univ.val =
      Multiset.map (eigenvalues B) Finset.univ.val := by
  have h1 := hA.roots_charpoly_eq_eigenvalues
  have h2 := hB.roots_charpoly_eq_eigenvalues
  rw [h, h2] at h1
  have h3 := congrArg (Multiset.map (RCLike.re : ℂ →+ ℝ)) h1
  simp only [Multiset.map_map] at h3
  rw [eigenvalues_of_isHermitian hA, eigenvalues_of_isHermitian hB]
  convert h3.symm using 2 <;> simp

theorem sum_eigenvalues_eq_of_charpoly_eq {A : Matrix T T ℂ} {B : Matrix T' T' ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (h : A.charpoly = B.charpoly) (g : ℝ → ℝ) :
    ∑ j, g (eigenvalues A j) = ∑ k, g (eigenvalues B k) := by
  have h1 := congrArg (fun s => (Multiset.map g s).sum)
    (map_eigenvalues_eq_of_charpoly_eq hA hB h)
  simp only [Multiset.map_map] at h1
  exact h1

theorem exists_eigenvalue_eq_of_charpoly_eq {A : Matrix T T ℂ} {B : Matrix T' T' ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (h : A.charpoly = B.charpoly) (j : T) :
    ∃ k, eigenvalues B k = eigenvalues A j := by
  have hm : eigenvalues A j ∈ Multiset.map (eigenvalues A) Finset.univ.val :=
    Multiset.mem_map_of_mem _ (Finset.mem_univ_val j)
  rw [map_eigenvalues_eq_of_charpoly_eq hA hB h] at hm
  obtain ⟨k, _, hk⟩ := Multiset.mem_map.1 hm
  exact ⟨k, hk⟩

theorem charpoly_submatrix (A : Matrix T T ℂ) (e : T' ≃ T) :
    (A.submatrix e e).charpoly = A.charpoly :=
  charpoly_reindex e.symm A

end Reindex

end

end B0110
