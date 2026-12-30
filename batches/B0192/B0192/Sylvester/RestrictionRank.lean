module

public import B0192.Sylvester.Derivation
public import B0192.Sylvester.RowPartition

@[expose] public section

namespace B0192

open Matrix LinearMap Module

variable {D : Type*} [DivisionRing D] {ι κ μ σ : Type*}
  [Fintype ι] [Fintype κ] [Fintype μ] [Fintype σ]

theorem exists_inner_inverse (A : Matrix ι κ D) :
    ∃ B : Matrix κ ι D, A * B * A = A := by
  obtain ⟨P, Q, L, R, h, hR, hL⟩ := exists_factorization A
  refine ⟨R * L, ?_⟩
  rw [← Matrix.mul_assoc, ← hR]
  conv_lhs => rhs; rw [h]
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc L, hL, Matrix.one_mul, ← h]

omit [Fintype ι] in
theorem range_mulVecRight_le_iff (X : Matrix ι σ D) (W : Matrix ι μ D) :
    range (mulVecRight X) ≤ range (mulVecRight W) ↔ ∃ Z, X = W * Z := by
  constructor
  · intro h
    classical
    have hex (j : σ) : ∃ v, W *ᵥ v = fun i => X i j := by
      apply h
      exact ⟨Pi.single j 1, by ext i; simp [mulVecRight_apply, mulVec_single]⟩
    choose z hz using hex
    refine ⟨of fun i j => z j i, ?_⟩
    ext i j
    exact (congrFun (hz j) i).symm
  · rintro ⟨Z, rfl⟩ _ ⟨v, rfl⟩
    exact ⟨Z *ᵥ v, by simp only [mulVecRight_apply, mulVec_mulVec]⟩

theorem exists_kernel_matrix (A : Matrix ι κ D) :
    ∃ X : Matrix κ κ D, A * X = 0 ∧ range (mulVecRight X) = ker (mulVecRight A) := by
  classical
  obtain ⟨B, h⟩ := exists_inner_inverse A
  have he : A * (1 - B * A) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, h, sub_self]
  refine ⟨_, he, le_antisymm ?_ ?_⟩
  · rintro _ ⟨v, rfl⟩
    rw [mem_ker, mulVecRight_apply, mulVecRight_apply, mulVec_mulVec, he, zero_mulVec]
  · intro v hv
    rw [mem_ker, mulVecRight_apply] at hv
    exact ⟨v, by rw [mulVecRight_apply, sub_mulVec, one_mulVec, ← mulVec_mulVec, hv,
      mulVec_zero, sub_zero]⟩

omit [Fintype ι] in
theorem columnRank_mul_add_finrank (A : Matrix ι κ D) (W : Matrix κ μ D) :
    columnRank (A * W) +
      finrank Dᵐᵒᵖ (range (mulVecRight W) ⊓ ker (mulVecRight A) : Submodule Dᵐᵒᵖ (κ → D)) =
        columnRank W := by
  rw [columnRank_eq_finrank_range, columnRank_eq_finrank_range, mulVecRight_mul, range_comp]
  let V := range (mulVecRight W)
  let f := mulVecRight A
  have h := finrank_range_add_finrank_ker (f.comp V.subtype)
  have he : (ker (f.comp V.subtype)).map V.subtype = V ⊓ ker f := by
    rw [LinearMap.ker_comp, Submodule.map_comap_eq, Submodule.range_subtype, inf_comm]
  have hd := (Submodule.equivMapOfInjective V.subtype V.subtype_injective
    (ker (f.comp V.subtype))).finrank_eq
  rw [he] at hd
  rw [hd, range_comp, Submodule.range_subtype] at h
  exact h

omit [Fintype ι] in
theorem columnRank_restriction (A : Matrix ι κ D) (W : Matrix κ μ D) :
    columnRank A + columnRank W ≤ Fintype.card κ + columnRank (A * W) ∧
    (columnRank A + columnRank W = Fintype.card κ + columnRank (A * W) ↔
      ker (mulVecRight A) ≤ range (mulVecRight W)) := by
  have ht := finrank_range_add_finrank_ker (mulVecRight A)
  rw [← columnRank_eq_finrank_range, finrank_pi_opposite] at ht
  have hw := columnRank_mul_add_finrank A W
  have hl : range (mulVecRight W) ⊓ ker (mulVecRight A) ≤ ker (mulVecRight A) := inf_le_right
  have hb := Submodule.finrank_mono hl
  refine ⟨by omega, fun h => ?_, fun h => ?_⟩
  · exact inf_eq_right.mp (Submodule.eq_of_le_of_finrank_eq hl (by omega))
  · rw [inf_eq_right.mpr h] at hw
    omega

end B0192
