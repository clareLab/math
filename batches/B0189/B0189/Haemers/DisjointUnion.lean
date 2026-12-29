module

public import B0189.Haemers.Multiplicativity
public import Mathlib.Data.Matrix.ColumnRowPartitioned

@[expose] public section

noncomputable section

namespace B0189

open Statements Matrix Filter Topology
open scoped ComplexOrder

open scoped Kronecker

variable {K : Type} [Field K]

theorem rank_add_rank_le {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
    [DecidableEq ι] [DecidableEq κ]
    (X : Matrix ι ν K) (Y : Matrix ν ι K) (Z : Matrix κ ν K) (W : Matrix ν κ K)
    (hX : X * W = 0) (hZ : Z * Y = 0) :
    (X * Y).rank + (Z * W).rank ≤ Fintype.card ν := by
  obtain ⟨L, R, h⟩ := exists_mul_mul_eq_one_of_rank (X * Y)
  obtain ⟨S, T, h'⟩ := exists_mul_mul_eq_one_of_rank (Z * W)
  have he : fromRows (L * X) (S * Z) * fromCols (Y * R) (W * T) = 1 := by
    rw [fromRows_mul_fromCols]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc L X Y, Matrix.mul_assoc L X W, Matrix.mul_assoc S Z Y,
      Matrix.mul_assoc S Z W, h, h', hX, hZ]
    simp [fromBlocks_one]
  have hle := (rank_mul_le_left (fromRows (L * X) (S * Z))
    (fromCols (Y * R) (W * T))).trans (rank_le_card_width _)
  rw [he, Matrix.rank_one, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hle
  exact hle

theorem disjointUnion_rel (G H : Graph)
    (i j : Fin G.n ⊕ Fin H.n) :
    (disjointUnion G H).rel (Fintype.equivFin _ i) (Fintype.equivFin _ j) ↔ sumRel G H i j := by
  simp [disjointUnion, ofRelation]

theorem fractionalHaemersBound_le_disjointUnion (K : Type) [Field K] (G H : Graph) :
    fractionalHaemersBound K G + fractionalHaemersBound K H ≤
      fractionalHaemersBound K (disjointUnion G H) := by
  refine le_csInf (fractionalHaemersValues_nonempty K (disjointUnion G H)) ?_
  rintro _ ⟨t, ht, M, hM, rfl⟩
  let e : (Fin G.n ⊕ Fin H.n) ≃ Fin (disjointUnion G H).n := Fintype.equivFin _
  let f := fun a : Fin G.n × Fin t => (e (.inl a.1), a.2)
  let g := fun a : Fin H.n × Fin t => (e (.inr a.1), a.2)
  obtain ⟨X, Y, hXY⟩ := exists_mul_eq_rank M
  let A := X.submatrix f id
  let B := Y.submatrix id f
  let C := X.submatrix g id
  let D := Y.submatrix id g
  have ha : IsFittingMatrix G t (A * B) := by
    change IsFittingMatrix G t ((X * Y).submatrix f f)
    rw [hXY]
    refine ⟨fun v i j => hM.1 _ _ _, fun v w hvw i j => hM.2 _ _ ?_ _ _⟩
    exact fun h => hvw ((disjointUnion_rel G H (.inl v) (.inl w)).1 h)
  have hc : IsFittingMatrix H t (C * D) := by
    change IsFittingMatrix H t ((X * Y).submatrix g g)
    rw [hXY]
    refine ⟨fun v i j => hM.1 _ _ _, fun v w hvw i j => hM.2 _ _ ?_ _ _⟩
    exact fun h => hvw ((disjointUnion_rel G H (.inr v) (.inr w)).1 h)
  have had : A * D = 0 := by
    change (X * Y).submatrix f g = 0
    rw [hXY]
    ext ⟨v, i⟩ ⟨w, j⟩
    exact hM.2 _ _ (fun h => (disjointUnion_rel G H (.inl v) (.inr w)).1 h) i j
  have hcb : C * B = 0 := by
    change (X * Y).submatrix g f = 0
    rw [hXY]
    ext ⟨v, i⟩ ⟨w, j⟩
    exact hM.2 _ _ (fun h => (disjointUnion_rel G H (.inr v) (.inl w)).1 h) i j
  have hle := rank_add_rank_le A B C D had hcb
  rw [Fintype.card_fin] at hle
  refine (add_le_add (fractionalHaemersBound_le ht ha) (fractionalHaemersBound_le ht hc)).trans ?_
  rw [← add_div, ← Nat.cast_add]
  gcongr

end B0189

end
