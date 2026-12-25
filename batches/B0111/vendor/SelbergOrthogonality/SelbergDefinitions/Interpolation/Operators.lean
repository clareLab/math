module

public import Mathlib.NumberTheory.ArithmeticFunction.Defs
public import SelbergDefinitions.Interpolation.Moments
public import SelbergDefinitions.Interpolation.Pieces
public import SelbergDefinitions.Interpolation.TwSigns

@[expose] public section

noncomputable section
open Finset Real MeasureTheory Set ArithmeticFunction
open scoped ComplexConjugate Classical

namespace Selberg.Interpolation

def mainLevels : Levels where
  k := 2
  two_le := le_rfl
  c := 1 / 25
  c_pos := by norm_num
  c_lt := by norm_num
  M := 7
  u i := 49 / 100 + 3 / 100 * i
  mono := fun a b h => by
    have : (a : ℝ) < b := by exact_mod_cast h
    simp only
    linarith
  nonneg := by norm_num
  first := by norm_num
  last := by norm_num

structure Data where
  d : ℕ
  L : ℕ
  e : ℕ
  w : ℂ
  A : ArithmeticFunction ℂ
  b : ArithmeticFunction ℂ

abbrev Idx := ℕ × ℕ × ℕ

namespace Data
variable (D : Data)

def bigP (a : ℕ) : ℝ := 2 ^ a * D.L

def Retained (I : Idx) : Prop := mainLevels.Retained (D.bigP I.1) I.2.1 I.2.2

def X (I : Idx) : ℝ := mainLevels.left (D.bigP I.1) I.2.1 I.2.2

def H (I : Idx) : ℝ := mainLevels.len (D.bigP I.1) I.2.1

def retSet (a : ℕ) : Finset (ℕ × ℕ) :=
  ((range 8) ×ˢ (range (mainLevels.count (D.bigP a) 7))).filter
    (fun ij => mainLevels.Retained (D.bigP a) ij.1 ij.2)

def scale (x : ℝ) : ℕ := ⌊logb 2 (x / D.L)⌋₊

def pieceSum (F : Idx → ℝ → ℂ) (x : ℝ) : ℂ :=
  if x < D.L then 0 else
    ∑ ij ∈ D.retSet (D.scale x),
      if x ∈ mainLevels.piece (D.bigP (D.scale x)) ij.1 ij.2 then F (D.scale x, ij) x else 0

def mom (g : ℕ → ℂ) (I : Idx) : Fin 2 → ℂ := moment 2 (D.X I) (D.H I) g

def Dz (z : Idx → Fin 2 → ℂ) (x : ℝ) : ℂ :=
  D.pieceSum (fun I y => recover 2 (D.X I) (D.H I) (z I) y) x

def S (f : ℝ → ℂ) (x : ℝ) : ℂ := ∑' m, D.A m * f (m * x)

def R (f : ℝ → ℂ) (x : ℝ) : ℂ := recR D.d D.L D.e D.w f x

def blockSmall (M : ℕ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  -∑ m ∈ Ico M (2 * M), D.A m * D.R f (m * x)

def blockLarge (M : ℕ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∑ m ∈ Ico M (2 * M), D.A m *
    ((∫ t in Ioi 0, (kap ((t / x - m) / blockB M) : ℂ) * f t) / (blockB M * x) +
      (∫ z in Icc (0 : ℝ) 1, (kap z : ℂ) * D.R f ((m + blockB M * z) * x)) - D.R f (m * x))

def block (Xr : ℝ) (M : ℕ) : (ℝ → ℂ) → ℝ → ℂ :=
  if (M : ℝ) ≤ Xr ^ (18 / 25 : ℝ) then D.blockSmall M else D.blockLarge M

def localErr (g : ℝ → ℂ) (I : Idx) (x : ℝ) : ℂ :=
  g x - recover 2 (D.X I) (D.H I) (D.mom (fun p => g p) I) x

def E (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  if x = 1 then ∑' j, D.block 1 (2 ^ j) f 1 else
    D.pieceSum (fun I y => ∑' j, D.localErr (D.block (D.X I) (2 ^ j) f) I y) x

def U (f : ℝ → ℂ) (x : ℝ) : ℂ := if x < D.L then -D.R f x else ∑' m, D.b m * D.E f (m * x)

def J (z : Idx → Fin 2 → ℂ) (x : ℝ) : ℂ := if x < D.L then 0 else ∑' m, D.b m * D.Dz z (m * x)

end Data
end Selberg.Interpolation
