module

public import B0189.Incidence.GraphObstruction

@[expose] public section

namespace B0189.Incidence

open MagicSquare

variable {ι : Type} {D : ι → ι → Prop} {R : Type} [Ring R]
  {d : IdempotentDimension R} {P : ι → R}

structure Representation (D : ι → ι → Prop) (d : IdempotentDimension R) (P : ι → R) : Prop where
  dimension : d.dim 1 = 5
  idempotent : ∀ i, P i * P i = P i
  unit : ∀ i, d.dim (P i) = 1
  orthogonal : ∀ i j, D i j → Orthogonal (P i) (P j)

structure SquareConfiguration (D : ι → ι → Prop) (a b s : ι) where
  fifth : ι
  row : Fin 3 → Outcome → ι
  col : Fin 3 → Outcome → ι
  first : row 0 (false, false) = a
  second : row 0 (true, false) = b
  value : col 1 (false, false) = s
  rows : ∀ i x y, x ≠ y → D (row i x) (row i y)
  cols : ∀ j x y, x ≠ y → D (col j x) (col j y)
  row_fifth : ∀ i x, D fifth (row i x)
  col_fifth : ∀ j x, D fifth (col j x)
  cross : ∀ i j x y, rowBit j x ≠ columnBit i j y → D (row i x) (col j y)

namespace Representation

variable (h : Representation D d P)

include h

theorem point (i j : ι) : IsPoint d (P i) (P j) :=
  ⟨h.idempotent j, (h.unit j).trans (h.unit i).symm⟩

theorem clique (u : ι) (v : Outcome → ι)
    (hv : ∀ x y, x ≠ y → D (v x) (v y)) (hu : ∀ x, D u (v x)) :
    IsClique d 1 (P u) (fun x => P (v x)) :=
  ⟨fun _ => h.idempotent _, fun _ => h.unit _, fun x y he => (h.orthogonal _ _ (hv x y he)).left,
    fun x => (h.orthogonal _ _ (hu x)).left, fun x => (h.orthogonal _ _ (hu x)).right⟩

theorem square [Algebra ℂ R] {a b s : ι} (c : SquareConfiguration D a b s) :
    ∃ X Y, IsGraphIdempotent (P a) (P b) (P s) X Y := by
  have he : IsSquare (fun i x => P (c.row i x)) (fun j y => P (c.col j y)) (1 - P c.fifth) :=
    isSquare_of_cliques (d := d) (t := 1) (by rw [h.dimension, mul_one])
      (h.idempotent _) (h.unit _)
      (fun i => h.clique _ _ (c.rows i) (c.row_fifth i))
      (fun j => h.clique _ _ (c.cols j) (c.col_fifth j))
      (fun i j x y e => (h.orthogonal _ _ (c.cross i j x y e)).left)
  simpa only [c.first, c.second, c.value] using he.graph

theorem frame [Algebra ℂ R] {J : Type} (a s : J → ι) (o : J)
    (ha : ∀ i j, i ≠ j → D (a i) (a j))
    (hs : ∀ i, i ≠ o → Nonempty (SquareConfiguration D (a i) (a o) (s i))) :
    ∃ f : Frame (fun i => P (a i)) (P (a o)), f.x o = P (a o) ∧ f.a o = P (a o) ∧
      ∀ i, i ≠ o → IsPair (P (s i)) (f.x i + f.x o) (f.a i + f.a o) := by
  refine Frame.exists_frame o (h.idempotent _) (fun i j e => (h.orthogonal _ _ (ha i j e)).left)
    (fun i => P (s i)) ?_
  intro i hi
  obtain ⟨c⟩ := hs i hi
  exact h.square c

end Representation

end B0189.Incidence
