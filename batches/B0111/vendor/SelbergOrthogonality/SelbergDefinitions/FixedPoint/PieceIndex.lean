module

public import SelbergDefinitions.FixedPoint.RowMass

@[expose] public section

noncomputable section
open Finset Real
open scoped Classical
open Selberg.Interpolation

namespace Selberg.FixedPoint

def RetI (L : ℕ) (I : ℕ × ℕ × ℕ) : Prop := I.2 ∈ retFin L I.1

def Xof (L : ℕ) (I : ℕ × ℕ × ℕ) : ℝ := mainLevels.left (lvP L I.1) I.2.1 I.2.2

def Hof (L : ℕ) (I : ℕ × ℕ × ℕ) : ℝ := mainLevels.len (lvP L I.1) I.2.1

def InPiece (L : ℕ) (I : ℕ × ℕ × ℕ) (x : ℝ) : Prop :=
  RetI L I ∧ x ∈ mainLevels.piece (lvP L I.1) I.2.1 I.2.2

def pieceOf (L p : ℕ) : ℕ × ℕ × ℕ :=
  if h : ∃ I, InPiece L I p then Classical.choose h else (0, 0, 0)

def vOf (L p : ℕ) : ℝ := ((p : ℝ) - Xof L (pieceOf L p)) / Hof L (pieceOf L p)

end Selberg.FixedPoint
