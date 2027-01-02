module

public import B0189.MagicSquare.Vectors
public import B0189.Petz.RadiusLaws

@[expose] public section

noncomputable section

namespace B0189.MagicSquare

open Matrix Statements
open scoped ComplexOrder

def size := 59 * 60 * 61 * 63

def blocks (s : SquareOutcome) := size / squareMultiplicity s

theorem size_eq : ∀ s, squareMultiplicity s * blocks s = size := by decide +kernel

abbrev Auxiliary := Matrix (Fin size) (Fin size) ℂ

def partition (s : SquareOutcome) :
    Fin (squareMultiplicity s) × Fin (blocks s) ≃ Fin size :=
  Fintype.equivOfCardEq (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin, size_eq])

def projection (x : SquareCopy) : Auxiliary :=
  reindex (partition x.1) (partition x.1) (blockProjection x.2)

theorem projection_mul (s : SquareOutcome) (i j : Fin (squareMultiplicity s)) :
    projection ⟨s, i⟩ * projection ⟨s, j⟩ =
      if i = j then projection ⟨s, i⟩ else 0 := by
  simp only [projection, ← coe_reindexAlgEquiv ℝ ℂ, ← map_mul, blockProjection_mul]
  split <;> simp

theorem projection_positive (x : SquareCopy) : (projection x).PosSemidef := by
  have h : (blockProjection (α := Fin (blocks x.1)) x.2).PosSemidef :=
    posSemidef_of_isSelfAdjoint_of_idempotent (isSelfAdjoint_blockProjection _)
      (by rw [blockProjection_mul, ite_eq_left rfl])
  exact h.submatrix (partition x.1).symm

private theorem complement_positive {ι : Type} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (h : P.PosSemidef) (he : P * P = P) : (1 - P).PosSemidef := by
  apply posSemidef_of_isSelfAdjoint_of_idempotent
    ((IsSelfAdjoint.one _).sub (show IsSelfAdjoint P from h.isHermitian))
  rw [sub_mul, one_mul, mul_sub, mul_one, he, sub_self, sub_zero]

theorem projection_le (x : SquareCopy) : (1 - projection x).PosSemidef := by
  obtain ⟨s, i⟩ := x
  exact complement_positive (projection_positive ⟨s, i⟩)
    ((projection_mul s i i).trans (ite_eq_left rfl))

theorem projection_trace (x : SquareCopy) : (projection x).trace = blocks x.1 := by
  rw [projection, trace_reindex, blockProjection, trace_diagonal, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x.2]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

end B0189.MagicSquare

end
