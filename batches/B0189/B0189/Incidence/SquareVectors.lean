module

public import B0189.Incidence.MeasurementResolution
public import B0189.MagicSquare.Vectors

@[expose] public section

noncomputable section

namespace B0189.Incidence.MeasurementRow

open MagicSquare Statements Matrix

def squareVector (e : Equiv.Perm (Fin 5)) (z : ℂ) (s : SquareOutcome) : Vector :=
  (z * amplitude s 0) • basis (e 0) + (amplitude s 1 : ℂ) • basis (e 1) +
    (amplitude s 2 : ℂ) • basis (e 2) + (amplitude s 3 : ℂ) • basis (e 3)

theorem squareVector_pairing (e : Equiv.Perm (Fin 5)) {z w : ℂ} (h : z * w = 1)
    (s t : SquareOutcome) :
    squareVector e z s ⬝ᵥ squareVector e w t = MagicSquare.pairing s t := by
  simp only [squareVector, add_dotProduct, smul_dotProduct, basis_left]
  norm_num [basis, MagicSquare.pairing]
  linear_combination (amplitude s 0 : ℂ) * amplitude t 0 * h

theorem squareVector_nonzero (e : Equiv.Perm (Fin 5)) {z w : ℂ} (h : z * w = 1)
    (s : SquareOutcome) : squareVector e z s ⬝ᵥ squareVector e w s ≠ 0 := by
  rw [squareVector_pairing e h, pairing_self]
  exact_mod_cast (weight_pos s).ne'

theorem squareVector_fifth (e : Equiv.Perm (Fin 5)) (z : ℂ) (s : SquareOutcome) :
    squareVector e z s (e 4) = 0 := by
  norm_num [squareVector, basis]

theorem squareVector_first (e : Equiv.Perm (Fin 5)) (z : ℂ) :
    squareVector e z (rowIndex 0 (false, false)) = z • basis (e 0) := by
  change (z * ((1 : ℤ) : ℂ)) • basis (e 0) + ((0 : ℤ) : ℂ) • basis (e 1) +
    ((0 : ℤ) : ℂ) • basis (e 2) + ((0 : ℤ) : ℂ) • basis (e 3) = _
  simp

theorem squareVector_second (e : Equiv.Perm (Fin 5)) (z : ℂ) :
    squareVector e z (rowIndex 0 (true, false)) = basis (e 1) := by
  change (z * ((0 : ℤ) : ℂ)) • basis (e 0) + ((1 : ℤ) : ℂ) • basis (e 1) +
    ((0 : ℤ) : ℂ) • basis (e 2) + ((0 : ℤ) : ℂ) • basis (e 3) = _
  simp

theorem squareVector_value (e : Equiv.Perm (Fin 5)) (z : ℂ) :
    squareVector e z (columnIndex 1 (false, false)) = direction (e 0) (e 1) z := by
  change (z * ((1 : ℤ) : ℂ)) • basis (e 0) + ((1 : ℤ) : ℂ) • basis (e 1) +
    ((0 : ℤ) : ℂ) • basis (e 2) + ((0 : ℤ) : ℂ) • basis (e 3) = _
  simp [direction]

end B0189.Incidence.MeasurementRow

end
