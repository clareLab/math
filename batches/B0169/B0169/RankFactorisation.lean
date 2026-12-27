module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import B0169.GenericRank

@[expose] public section

namespace B0169

open Module Matrix

variable {K : Type*} [Field K] {m n o : Type*} [Fintype m] [Fintype n] [Fintype o]

omit [Fintype m] in
theorem rank_add_le_add (A B : Matrix m n K) : (A + B).rank ≤ A.rank + B.rank := by
  rw [Matrix.rank, Matrix.rank, Matrix.rank, Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

omit [Fintype m] in
theorem rank_smul_le (c : K) (A : Matrix m n K) : (c • A).rank ≤ A.rank := by
  rw [Matrix.rank, Matrix.rank]
  refine Submodule.finrank_mono ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨c • x, by simp⟩

omit [Fintype m] in
theorem rank_smul_of_ne_zero {c : K} (hc : c ≠ 0) (A : Matrix m n K) : (c • A).rank = A.rank := by
  refine le_antisymm (rank_smul_le c A) ?_
  have h := rank_smul_le c⁻¹ (c • A)
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at h

theorem finrank_le_finrank_map_add {V W : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [AddCommGroup W] [Module K W] (f : V →ₗ[K] W) (U : Submodule K V) :
    finrank K U ≤ finrank K (U.map f) + finrank K (LinearMap.ker f) := by
  have h := LinearMap.finrank_range_add_finrank_ker (f.domRestrict U)
  rw [LinearMap.range_domRestrict] at h
  let g : LinearMap.ker (f.domRestrict U) →ₗ[K] LinearMap.ker f :=
    (U.subtype.comp (LinearMap.ker (f.domRestrict U)).subtype).codRestrict (LinearMap.ker f)
      fun x => by
        have hx := x.2
        rw [LinearMap.mem_ker, LinearMap.domRestrict_apply] at hx
        exact hx
  have hg : Function.Injective g := by
    intro x y hxy
    have h1 := congrArg (fun z : LinearMap.ker f => (z : V)) hxy
    exact Subtype.ext (Subtype.ext h1)
  have h2 := LinearMap.finrank_le_finrank_of_injective hg
  omega

omit [Fintype m] in
theorem rank_add_rank_le_rank_mul_add (A : Matrix m n K) (B : Matrix n o K) :
    A.rank + B.rank ≤ (A * B).rank + Fintype.card n := by
  have h1 := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at h1
  have h2 := finrank_le_finrank_map_add A.mulVecLin (LinearMap.range B.mulVecLin)
  have h3 : (A * B).rank = finrank K ((LinearMap.range B.mulVecLin).map A.mulVecLin) := by
    rw [Matrix.rank, Matrix.mulVecLin_mul, LinearMap.range_comp]
  rw [Matrix.rank, Matrix.rank]
  omega

omit [Fintype m] in
theorem rank_mul_eq_of_rank_eq {A : Matrix m n K} (hA : A.rank = Fintype.card n)
    (B : Matrix n o K) : (A * B).rank = B.rank := by
  have h := rank_add_rank_le_rank_mul_add A B
  have h' := rank_mul_le_right A B
  omega

theorem rank_le_rank_transpose_mul_mul_add {P : Matrix m n K} (hP : P.rank = Fintype.card n)
    (B : Matrix m m K) : B.rank ≤ (Pᵀ * B * P).rank + 2 * (Fintype.card m - Fintype.card n) := by
  have h1 := rank_add_rank_le_rank_mul_add B P
  have h2 := rank_add_rank_le_rank_mul_add Pᵀ (B * P)
  rw [rank_transpose, ← Matrix.mul_assoc] at h2
  have h3 : P.rank ≤ Fintype.card m := rank_le_card_height P
  omega

omit [Fintype m] in
theorem det_smul_eq_mul_adjugate_mul [DecidableEq n] (N : Matrix m n K) (I : Fin N.rank → m)
    (J : Fin N.rank → n) (hdet : (N.submatrix I J).det ≠ 0) :
    (N.submatrix I J).det • N =
      N.submatrix id J * adjugate (N.submatrix I J) * N.submatrix I id := by
  classical
  set C : Matrix m (Fin N.rank) K := N.submatrix id J
  set S : Matrix n (Fin N.rank) K := Matrix.of fun b k => if J k = b then 1 else 0
  have hCS : C = N * S := by
    ext i k
    simp [C, S, Matrix.mul_apply]
  have hC1 : N.rank ≤ C.rank := le_rank_of_submatrix_det_ne_zero C I id hdet
  have hC2 : C.rank ≤ N.rank := by
    rw [hCS]
    exact rank_mul_le_left N S
  have hle : LinearMap.range C.mulVecLin ≤ LinearMap.range N.mulVecLin := by
    rw [hCS, Matrix.mulVecLin_mul, LinearMap.range_comp]
    exact LinearMap.map_le_range
  have heq : LinearMap.range C.mulVecLin = LinearMap.range N.mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq hle (by
      have : C.rank = N.rank := le_antisymm hC2 hC1
      exact this)
  have hcol : ∀ b : n, ∃ x : Fin N.rank → K, C *ᵥ x = fun i => N i b := by
    intro b
    have hb : (fun i => N i b) ∈ LinearMap.range N.mulVecLin :=
      ⟨Pi.single b 1, by
        ext i
        simp [Matrix.mulVec_single]⟩
    rw [← heq] at hb
    obtain ⟨x, hx⟩ := hb
    exact ⟨x, hx⟩
  choose x hx using hcol
  set Xm : Matrix (Fin N.rank) n K := Matrix.of fun k b => x b k
  have hCX : C * Xm = N := by
    ext i b
    have := congrFun (hx b) i
    simpa [Xm, Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
  have hrow : N.submatrix I id = N.submatrix I J * Xm := by
    ext i b
    have h := congrFun (congrFun hCX (I i)) b
    rw [Matrix.mul_apply] at h
    rw [Matrix.submatrix_apply, Matrix.mul_apply, id, ← h]
    rfl
  rw [hrow, Matrix.mul_assoc, ← Matrix.mul_assoc (adjugate _), adjugate_mul, Matrix.smul_mul,
    Matrix.one_mul, Matrix.mul_smul, hCX]

end B0169
