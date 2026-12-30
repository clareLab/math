module

public import B0194.Rank.RowRelations

@[expose] public noncomputable section

namespace B0194

open Matrix

universe u

variable {D : Type*} [DivisionRing D] {ι κ μ α ν : Type u}
  [Fintype ι] [Fintype κ] [Fintype μ] [Fintype α] [Fintype ν]

omit [Fintype κ] in
theorem rowRelations_schur (A : Matrix ι κ D) (B : Matrix ι μ D)
    (C : Matrix μ κ D) (U V : Matrix μ μ D) [DecidableEq μ]
    (hu : U * V = 1) (hv : V * U = 1) :
    rowRelations (fromRows A C) (fromRows B U) = LinearMap.range (A - B * V * C).vecMulLinear := by
  ext x
  rw [mem_rowRelations]
  constructor
  · rintro ⟨v, h, rfl⟩
    rw [vecMul_fromRows] at h
    have hh := congrArg (fun z => z ᵥ* V) h
    rw [Matrix.add_vecMul, vecMul_vecMul, vecMul_vecMul, hu, vecMul_one, zero_vecMul] at hh
    refine ⟨v ∘ Sum.inl, ?_⟩
    change (v ∘ Sum.inl) ᵥ* (A - B * V * C) = _
    rw [vecMul_sub, ← vecMul_vecMul, vecMul_fromRows, eq_neg_of_add_eq_zero_right hh,
      neg_vecMul, sub_eq_add_neg]
  · rintro ⟨v, rfl⟩
    refine ⟨Sum.elim v (-(v ᵥ* (B * V))), ?_, ?_⟩
    · rw [sumElim_vecMul_fromRows, neg_vecMul, vecMul_vecMul, Matrix.mul_assoc,
        hv, Matrix.mul_one, add_neg_cancel]
    · change _ = v ᵥ* (A - B * V * C)
      rw [sumElim_vecMul_fromRows, neg_vecMul, vecMul_vecMul, vecMul_sub, sub_eq_add_neg]

omit [Fintype κ] [Fintype μ] in
theorem mem_rowRelations_range (A : Matrix ι κ D) (B : Matrix ι μ D) (x : κ → D) :
    x ∈ rowRelations A B ↔ Sum.elim x 0 ∈ LinearMap.range (fromCols A B).vecMulLinear := by
  rw [mem_rowRelations]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v, (vecMul_fromCols A B v).trans (by rw [hv])⟩
  rintro ⟨v, hv⟩
  change v ᵥ* fromCols A B = _ at hv
  rw [vecMul_fromCols] at hv
  exact ⟨v, funext fun j => congrFun hv (Sum.inr j), funext fun i => congrFun hv (Sum.inl i)⟩

omit [Fintype κ] [Fintype μ] [Fintype ν] in
theorem rowRelations_eliminate (A : Matrix ι κ D) (B : Matrix ι μ D)
    (M : Matrix α (κ ⊕ μ) D) (C : Matrix α ν D)
    (h : LinearMap.range (fromCols A B).vecMulLinear = rowRelations M C) :
    rowRelations A B = rowRelations (M.submatrix id Sum.inl)
      (fromCols (M.submatrix id Sum.inr) C) := by
  let P := M.submatrix id (Sum.inl : κ → κ ⊕ μ)
  let Q := M.submatrix id (Sum.inr : μ → κ ⊕ μ)
  have he : M = fromCols P Q := by ext i (j | j) <;> rfl
  ext x
  change x ∈ rowRelations A B ↔ x ∈ rowRelations P (fromCols Q C)
  rw [mem_rowRelations_range, h, he, mem_rowRelations, mem_rowRelations]
  constructor
  · rintro ⟨v, hv, hx⟩
    rw [vecMul_fromCols] at hx
    refine ⟨v, (vecMul_cols_eq_zero _ _ _).mpr ⟨?_, hv⟩, ?_⟩
    · exact funext fun j => congrFun hx (Sum.inr j)
    · exact funext fun j => congrFun hx (Sum.inl j)
  rintro ⟨v, hv, hx⟩
  obtain ⟨h0, hc⟩ := (vecMul_cols_eq_zero _ _ _).mp hv
  refine ⟨v, hc, ?_⟩
  rw [vecMul_fromCols]
  exact congrArg₂ Sum.elim hx h0

end B0194
