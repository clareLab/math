module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

namespace B0091

noncomputable section

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

def imageCard (q : ℕ) (T : Matrix m n ℤ) : ℕ :=
  Nat.card (LinearMap.range (T.map (Int.cast : ℤ → ZMod q)).mulVecLin)

def rationalRank (T : Matrix m n ℤ) : ℕ :=
  (T.map (Int.cast : ℤ → ℚ)).rank

def determinantalDivisor (r : ℕ) (T : Matrix m n ℤ) : ℤ :=
  (Finset.univ : Finset ((Fin r ↪ m) × (Fin r ↪ n))).gcd fun e => (T.submatrix e.1 e.2).det

end

end B0091
