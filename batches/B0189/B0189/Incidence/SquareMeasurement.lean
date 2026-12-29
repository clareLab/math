module

public import B0189.Incidence.SquareVectors

@[expose] public section

noncomputable section

namespace B0189.Incidence.MeasurementRow

open MagicSquare Statements Matrix

structure SquareMeasurement (n : ℕ) where
  e : Equiv.Perm (Fin 5)
  p : Resolution n
  z : Fin n → ℂ
  w : Fin n → ℂ
  inverse : ∀ i, z i * w i = 1

namespace SquareMeasurement

variable {n : ℕ} (a : SquareMeasurement n)

def X (s : SquareOutcome) (i : Fin n) := squareVector a.e (a.z i) s

def Y (s : SquareOutcome) (i : Fin n) := squareVector a.e (a.w i) s

theorem diagonal (s : SquareOutcome) (i : Fin n) : a.X s i ⬝ᵥ a.Y s i ≠ 0 :=
  squareVector_nonzero _ (a.inverse i) _

def vertex (s : SquareOutcome) : MeasurementRow :=
  if s = rowIndex 0 (false, false) then axis (a.e 0)
  else if s = rowIndex 0 (true, false) then axis (a.e 1)
  else a.p.row (a.X s) (a.Y s) (a.diagonal s)

theorem projective (s : SquareOutcome) : (a.vertex s).Projective := by
  unfold vertex
  split_ifs
  · exact axis_projective _
  · exact axis_projective _
  · exact a.p.projective _ _ _

theorem count (s : SquareOutcome) (hn : 0 < n) : (a.vertex s).n ≤ n := by
  unfold vertex
  split_ifs
  · exact hn
  · exact hn
  · exact le_rfl

theorem represents (s : SquareOutcome) : a.p.Represents (a.vertex s) (a.X s) (a.Y s) := by
  unfold vertex
  split_ifs with h k
  · subst s
    intro i j _
    refine ⟨a.w i, a.z i, ?_, ?_⟩
    · rw [X, squareVector_first, smul_smul, mul_comm, a.inverse, one_smul]
      rfl
    · rw [Y, squareVector_first, smul_smul, a.inverse, one_smul]
      rfl
  · subst s
    intro i j _
    refine ⟨1, 1, ?_, ?_⟩
    · rw [X, squareVector_second, one_smul]
      rfl
    · rw [Y, squareVector_second, one_smul]
      rfl
  · exact a.p.represents _ _ _

theorem disjoint {s t : SquareOutcome} (h : MagicSquare.pairing s t = 0) :
    (a.vertex s).Disjoint (a.vertex t) := by
  apply (a.represents s).disjoint (a.represents t)
  intro i _
  simp [X, Y, squareVector_pairing a.e (a.inverse i), pairing_symm t s, h]

theorem fifth (s : SquareOutcome) : (axis (a.e 4)).Disjoint (a.vertex s) := by
  apply (a.p.represents_axis _).disjoint (a.represents s)
  intro i _
  simp only [basis_left, basis_right, X, Y, squareVector_fifth, and_self]

def value : MeasurementRow := a.vertex (columnIndex 1 (false, false))

theorem value_eq :
    a.value = a.p.row (fun i => direction (a.e 0) (a.e 1) (a.z i))
      (fun i => direction (a.e 0) (a.e 1) (a.w i))
      (by simpa only [X, Y, squareVector_value] using
        a.diagonal (columnIndex 1 (false, false))) := by
  unfold value vertex
  rw [ite_eq_right (by decide), ite_eq_right (by decide)]
  congr 1
  · funext i
    exact squareVector_value _ _
  · funext i
    exact squareVector_value _ _

def configuration : SquareConfiguration Disjoint (axis (a.e 0)) (axis (a.e 1)) a.value where
  fifth := axis (a.e 4)
  row i x := a.vertex (rowIndex i x)
  col j y := a.vertex (columnIndex j y)
  first := by rw [vertex, ite_eq_left rfl]
  second := by rw [vertex, ite_eq_right (by decide), ite_eq_left rfl]
  value := rfl
  rows i x y h := a.disjoint (pairing_context (rowIndex i x).1 x y h)
  cols j x y h := a.disjoint (pairing_context (columnIndex j x).1 x y h)
  row_fifth _ _ := a.fifth _
  col_fifth _ _ := a.fifth _
  cross i j x y h := a.disjoint (pairing_cross i j x y h)

end SquareMeasurement

end B0189.Incidence.MeasurementRow

end
