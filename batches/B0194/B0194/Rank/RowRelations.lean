module

public import B0194.Rank.RowRank
public import B0194.Rank.Intersection

@[expose] public noncomputable section

namespace B0194

open Matrix Module

variable {D ι κ μ α ν : Type*} [DivisionRing D] [Fintype ι] [Fintype α]
  (A : Matrix ι κ D) (B : Matrix ι μ D) (C : Matrix α κ D) (F : Matrix α ν D)

def rowRelations : Submodule D (κ → D) :=
  (LinearMap.ker B.vecMulLinear).map A.vecMulLinear

theorem mem_rowRelations {v : κ → D} :
    v ∈ rowRelations A B ↔ ∃ x : ι → D, x ᵥ* B = 0 ∧ x ᵥ* A = v := Iff.rfl

theorem vecMul_cols_eq_zero (x : ι → D) :
    x ᵥ* fromCols A B = 0 ↔ x ᵥ* A = 0 ∧ x ᵥ* B = 0 := by
  rw [vecMul_fromCols]
  exact ⟨fun h => ⟨funext fun i => congrFun h (Sum.inl i),
    funext fun j => congrFun h (Sum.inr j)⟩,
    fun ⟨ha, hb⟩ => by rw [ha, hb]; ext (i | j) <;> rfl⟩

theorem finrank_rowRelations :
    finrank D (rowRelations A B) + rowRank B = rowRank (fromCols A B) := by
  let V := LinearMap.ker B.vecMulLinear
  let W := LinearMap.ker (fromCols A B).vecMulLinear
  let f := A.vecMulLinear.domRestrict V
  have hw : W ≤ V := fun x hx => ((vecMul_cols_eq_zero A B x).mp hx).2
  have hk : LinearMap.ker f = W.comap V.subtype := by
    ext x
    change x.val ᵥ* A = 0 ↔ x.val ᵥ* fromCols A B = 0
    rw [vecMul_cols_eq_zero, and_iff_left (show x.val ᵥ* B = 0 from x.property)]
  have he := f.finrank_range_add_finrank_ker
  have h1 := B.vecMulLinear.finrank_range_add_finrank_ker
  have h2 := (fromCols A B).vecMulLinear.finrank_range_add_finrank_ker
  rw [hk, (Submodule.comapSubtypeEquivOfLe hw).finrank_eq] at he
  rw [rowRelations, ← LinearMap.range_domRestrict, rowRank_eq_range, rowRank_eq_range]
  change finrank D (LinearMap.range f) + _ = _
  unfold W V at he
  omega

theorem rowRelations_stacked :
    rowRelations (fromRows A C) (fromBlocks B 0 0 F) = rowRelations A B ⊔ rowRelations C F := by
  ext v
  rw [Submodule.mem_sup, mem_rowRelations]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [vecMul_fromRows]
    rw [vecMul_fromBlocks] at hx
    simp only [Matrix.vecMul_zero, add_zero, zero_add] at hx
    exact ⟨_, (mem_rowRelations A B).mpr ⟨x ∘ Sum.inl,
      funext fun j => congrFun hx (Sum.inl j), rfl⟩, _,
      (mem_rowRelations C F).mpr ⟨x ∘ Sum.inr, funext fun j => congrFun hx (Sum.inr j), rfl⟩, rfl⟩
  rintro ⟨v, hv, w, hw, rfl⟩
  obtain ⟨x, hx, rfl⟩ := (mem_rowRelations A B).mp hv
  obtain ⟨y, hy, rfl⟩ := (mem_rowRelations C F).mp hw
  refine ⟨Sum.elim x y, ?_, sumElim_vecMul_fromRows _ _ _ _⟩
  rw [vecMul_fromBlocks]
  change Sum.elim (x ᵥ* B + y ᵥ* 0) (x ᵥ* 0 + y ᵥ* F) = 0
  rw [hx, hy, Matrix.vecMul_zero, Matrix.vecMul_zero, add_zero, add_zero]
  ext (i | i) <;> rfl

end B0194
