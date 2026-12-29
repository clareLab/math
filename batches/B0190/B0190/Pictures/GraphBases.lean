module

public import B0190.Pictures.GraphSubspaces
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

namespace B0190

noncomputable section

open Module Matrix

variable {k V ι : Type*} [Field k] [AddCommGroup V] [Module k V] {m t : ℕ}

theorem exists_basis_embedding [FiniteDimensional k V] {x : ι → V}
    (hx : LinearIndependent k x) (hm : finrank k V = m) :
    ∃ (B : Basis (Fin m) k V) (e : ι ↪ Fin m), ∀ i, B (e i) = x i := by
  classical
  let s := hx.linearIndepOn_id.extend (Set.subset_univ _)
  let b : Basis s k V := Basis.extend hx.linearIndepOn_id
  let : Fintype s := FiniteDimensional.fintypeBasisIndex b
  let f := Fintype.equivFinOfCardEq ((finrank_eq_card_basis b).symm.trans hm)
  let g : ι ↪ s := {
    toFun i := ⟨x i, Basis.subset_extend hx.linearIndepOn_id (Set.mem_range_self i)⟩
    inj' := fun _ _ h => hx.injective (congrArg Subtype.val h) }
  refine ⟨b.reindex f, g.trans f.toEmbedding, fun i => ?_⟩
  change b.reindex f (f (g i)) = x i
  rw [Basis.reindex_apply, Equiv.symm_apply_apply]
  exact Basis.extend_apply_self _ _

abbrev DoubleSpace (k : Type*) (m : ℕ) := (Fin m → k) × (Fin m → k)

abbrev DoubleBasis (k : Type*) [Field k] (m : ℕ) :=
  Basis (Fin (m + m)) k (DoubleSpace k m)

def sumIndex (b : Bool) (i : Fin t) : Fin t ⊕ Fin t :=
  if b then .inr i else .inl i

theorem exists_graph_basis (A : Matrix (Fin m) (Fin m) k) (b : Bool)
    (h₁ : b = false → A = 1) (h₂ : b = true → t ≤ (A - 1).rank) (ht : t ≤ m) :
    ∃ (B : DoubleBasis k m) (e : Fin t ⊕ Fin t ↪ Fin (m + m)), ∀ i,
      (A.mulVecLin.prodMap (LinearMap.id : (Fin m → k) →ₗ[k] (Fin m → k)))
        (B (e (.inl i))) = B (e (sumIndex b i)) := by
  classical
  have hd : finrank k (DoubleSpace k m) = m + m := by
    simp [DoubleSpace, finrank_prod]
  cases b
  · have hh : t ≤ finrank k (LinearMap.range
        ((0 : (Fin m → k) →ₗ[k] (Fin m → k)) - LinearMap.id)) := by
      rw [zero_sub, LinearMap.range_neg, LinearMap.range_id, finrank_top]
      simpa using ht
    obtain ⟨x, hx⟩ := exists_independent_graphs _ hh
    obtain ⟨B, e, _⟩ := exists_basis_embedding hx hd
    refine ⟨B, e, fun i => ?_⟩
    rw [h₁ rfl]
    simp [sumIndex]
  · have hh : t ≤ finrank k (LinearMap.range (A.mulVecLin - LinearMap.id)) := by
      have he := h₂ rfl
      rw [Matrix.rank, ← Matrix.toLin'_apply', map_sub, Matrix.toLin'_one] at he
      exact he
    obtain ⟨x, hx⟩ := exists_independent_graphs _ hh
    obtain ⟨B, e, he⟩ := exists_basis_embedding hx hd
    exact ⟨B, e, fun i => by rw [he, he]; rfl⟩

def stabilizedMatrix (B : DoubleBasis k m) (A : Matrix (Fin m) (Fin m) k) :=
  LinearMap.toMatrix B B (A.mulVecLin.prodMap (LinearMap.id : (Fin m → k) →ₗ[k] (Fin m → k)))

theorem stabilizedMatrix_one (B : DoubleBasis k m) :
    stabilizedMatrix B 1 = 1 := by
  unfold stabilizedMatrix
  rw [show (1 : Matrix (Fin m) (Fin m) k).mulVecLin.prodMap
    (LinearMap.id : (Fin m → k) →ₗ[k] (Fin m → k)) = LinearMap.id by
      ext x <;> simp, LinearMap.toMatrix_id]

theorem stabilizedMatrix_mul (B : DoubleBasis k m) (A C : Matrix (Fin m) (Fin m) k) :
    stabilizedMatrix B (A * C) = stabilizedMatrix B A * stabilizedMatrix B C := by
  unfold stabilizedMatrix
  rw [← LinearMap.toMatrix_comp B B B]
  congr 1
  ext x <;> simp

theorem rank_stabilizedMatrix_sub_le (B : DoubleBasis k m) (A C : Matrix (Fin m) (Fin m) k) :
    (stabilizedMatrix B A - stabilizedMatrix B C).rank ≤ (A - C).rank := by
  let f := (A - C).mulVecLin
  let g := (LinearMap.inl k (Fin m → k) (Fin m → k)).comp (LinearMap.range f).subtype
  rw [stabilizedMatrix, stabilizedMatrix, ← map_sub, rank_eq_finrank_range_toLin _ B B,
    Matrix.toLin_toMatrix]
  refine le_trans (Submodule.finrank_mono ?_) g.finrank_range_le
  rintro _ ⟨x, rfl⟩
  refine ⟨⟨f x.1, x.1, rfl⟩, ?_⟩
  simp [g, f]

end

end B0190
