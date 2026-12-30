module

public import B0192.Coproduct.HNNDerivation
public import B0192.Sylvester.IncidenceRank

@[expose] public section

namespace B0192.RingHNNExtension

universe u

open Matrix

variable {E D F : Type u} [DivisionRing E] [DivisionRing D] [DivisionRing F]
  {f g : E →+* D} {U : DivRep (RingHNNExtension f g)}
  {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype ι] in
theorem columnRank_fromCols_add_mul (P Q : Matrix ι κ F) (T S : Matrix κ κ F)
    [DecidableEq κ] (h : T * S = 1) :
    columnRank (fromCols (P + Q * T) (Q * T)) = columnRank (fromCols P Q) := by
  apply le_antisymm
  · have he : fromCols (P + Q * T) (Q * T) = fromCols P Q * fromBlocks 1 0 T T := by
      rw [fromCols_mul_fromBlocks, Matrix.mul_one, Matrix.mul_zero, zero_add]
    rw [he]
    exact columnRank_mul_le_left _ _
  · have he : fromCols P Q = fromCols (P + Q * T) (Q * T) * fromBlocks 1 0 (-1) S := by
      rw [fromCols_mul_fromBlocks, Matrix.mul_one, Matrix.mul_zero, zero_add,
        Matrix.mul_neg, Matrix.mul_one, add_neg_cancel_right, Matrix.mul_assoc, h, Matrix.mul_one]
    rw [he]
    exact columnRank_mul_le_left _ _

def incidenceMatrix (f g : E →+* D) (P Q : Matrix ι κ D) :
    Matrix ι κ (RingHNNExtension f g) :=
  Matrix.of fun i j => of f g (P i j) + of f g (Q i j) * t f g

def translatedMatrix (f g : E →+* D) (Q : Matrix ι κ D) :
    Matrix ι κ (RingHNNExtension f g) :=
  Matrix.of fun i j => of f g (Q i j) * t f g

omit [Fintype ι] in
theorem translatedMatrix_mul [DecidableEq μ] (Q : Matrix ι κ D) (W : Matrix κ μ E) :
    (translatedMatrix f g Q).map U.map * W.map (U.map.comp ((of f g).comp f)) =
      (Q * W.map g).map (U.map.comp (of f g)) * diagonal (fun _ => U.map (t f g)) := by
  ext i j
  rw [Matrix.mul_diagonal, Matrix.map_apply, Matrix.mul_apply, Matrix.mul_apply,
    RingHom.comp_apply, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  change U.map (of f g (Q i k) * t f g) * U.map (of f g (f (W k j))) =
    U.map (of f g (Q i k * g (W k j))) * U.map (t f g)
  rw [← map_mul, ← map_mul, mul_assoc, t_mul_of, map_mul (of f g), mul_assoc]

theorem incidenceCost_eq [DecidableEq μ] (P Q : Matrix ι κ D) (W : Matrix κ μ E) :
    incidenceCost (U.map.comp ((of f g).comp f))
      ((incidenceMatrix f g P Q).map U.map) ((translatedMatrix f g Q).map U.map) W =
    Fintype.card κ - columnRank W +
      columnRank (fromCols (P * W.map f) (Q * W.map g)) := by
  let l := U.map.comp (of f g)
  let e := U.map.comp ((of f g).comp f)
  let T := diagonal (fun _ : μ => U.map (t f g))
  let S := diagonal (fun _ : μ => U.map (tInv f g))
  have ht : T * S = 1 := by
    unfold T S
    rw [diagonal_mul_diagonal]
    simp [← map_mul, t_mul_tInv]
  have ha : (incidenceMatrix f g P Q).map U.map =
      P.map l + (translatedMatrix f g Q).map U.map := by
    ext i j
    exact map_add U.map _ _
  have hp : P.map l * W.map e = (P * W.map f).map l := Matrix.map_mul.symm
  have hc : fromCols ((P * W.map f).map l) ((Q * W.map g).map l) =
      (fromCols (P * W.map f) (Q * W.map g)).map l := by ext i (j | j) <;> rfl
  unfold incidenceCost
  rw [ha, Matrix.add_mul, translatedMatrix_mul, hp,
    columnRank_fromCols_add_mul _ _ T S ht, hc, columnRank_map]

theorem incidence_rank (hu : U.IsUniversal) (hr : IsSylvesterDomain (RingHNNExtension f g))
    (P Q : Matrix ι κ D) :
    IsIncidenceRank (U.map.comp ((of f g).comp f)) ((incidenceMatrix f g P Q).map U.map)
      (fun _ W => Fintype.card κ - columnRank W +
        columnRank (fromCols (P * W.map f) (Q * W.map g))) := by
  classical
  refine incidence_rank_of_derivation hu hr _ _ (translatedMatrix f g Q)
    _ (fun n W => (incidenceCost_eq P Q W).symm) ?_
  intro l w hw
  obtain ⟨δ, hd, hl, ht, _⟩ := exists_derivation (l.comp U.map) w (f := f) (g := g) hw
  refine ⟨δ, 0, hd, fun a => hl (f a), ?_⟩
  rw [Matrix.zero_mul, add_zero]
  ext i j : 1
  rw [Matrix.mul_diagonal]
  change δ (of f g (P i j) + of f g (Q i j) * t f g) =
    (l.comp U.map) (of f g (Q i j) * t f g) * w
  rw [map_add, hl, zero_add, hd, hl, zero_mul, zero_add, ht, map_mul, mul_assoc]

end B0192.RingHNNExtension
