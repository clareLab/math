module

public import B0189.Incidence.SquareMeasurement

@[expose] public section

noncomputable section

namespace B0189.Incidence.MeasurementRow

open MagicSquare Statements Matrix
open scoped Classical ComplexOrder

def Restricted (s : Finset MeasurementRow) (u v : s) := Disjoint u.val v.val

def axes := Finset.univ.image axis

theorem mem_axes (i : Fin 5) : axis i ∈ axes :=
  Finset.mem_image_of_mem _ (Finset.mem_univ _)

theorem axes_bounds : Bounds axes 5 0 :=
  Bounds.image (m := 0) Finset.univ axis (by simp) (fun _ _ => le_rfl)

def coordinate {s : Finset MeasurementRow} (ha : axes ⊆ s) (i : Fin 5) : s :=
  ⟨axis i, ha (mem_axes i)⟩

namespace SquareMeasurement

variable {n : ℕ} (a : SquareMeasurement n)

def rows := Finset.univ.image a.vertex

theorem mem_rows (i : SquareOutcome) : a.vertex i ∈ a.rows :=
  Finset.mem_image_of_mem _ (Finset.mem_univ _)

theorem value_mem : a.value ∈ a.rows := a.mem_rows _

theorem rows_projective {t : MeasurementRow} (h : t ∈ a.rows) : t.Projective := by
  obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp h
  exact a.projective s

theorem bounds (hn : 0 < n) : Bounds a.rows 24 (24 * (n - 1)) := by
  apply Bounds.image
  · simp [SquareOutcome]
  · intro i _
    rw [Nat.sub_add_cancel hn]
    exact a.count _ hn

def restrict {s : Finset MeasurementRow} (ha : axes ⊆ s) (h : a.rows ⊆ s) :
    SquareConfiguration (Restricted s) (coordinate ha (a.e 0)) (coordinate ha (a.e 1))
      (⟨a.value, h a.value_mem⟩ : s) where
  fifth := coordinate ha (a.e 4)
  row i x := ⟨a.vertex (rowIndex i x), h (a.mem_rows _)⟩
  col j y := ⟨a.vertex (columnIndex j y), h (a.mem_rows _)⟩
  first := Subtype.ext a.configuration.first
  second := Subtype.ext a.configuration.second
  value := rfl
  rows := a.configuration.rows
  cols := a.configuration.cols
  row_fifth := a.configuration.row_fifth
  col_fifth := a.configuration.col_fifth
  cross := a.configuration.cross

def permutation (i : Fin 5) : Equiv.Perm (Fin 5) :=
  (Equiv.swap 1 2).trans (Equiv.swap 0 i)

theorem permutation_zero (i : Fin 5) : permutation i 0 = i := by
  simp [permutation, Equiv.swap_apply_def]

theorem permutation_one (i : Fin 5) (h : i ≠ 2) : permutation i 1 = 2 := by
  simp [permutation, Equiv.swap_apply_def, h.symm]

def scalar (i : Fin 5) (x y : ℂ) (h : x * y = 1) : SquareMeasurement 1 :=
  ⟨permutation i, Resolution.trivial, fun _ => x, fun _ => y, fun _ => h⟩

def unit (i : Fin 5) := scalar i 1 1 (one_mul _)

def quadratic := scalar 0 (6 - quadraticUnit) quadraticUnit (by
  linear_combination -quadraticUnit_eq)

def sign (P : Effect) (hp : P.PosSemidef) (hi : P * P = P) : SquareMeasurement 2 :=
  ⟨permutation 0, Resolution.dichotomy P hp hi, ![-1, 1], ![-1, 1], by
    intro i
    fin_cases i <;> simp⟩

theorem scalar_X (i : Fin 5) (hi : i ≠ 2) (x y : ℂ) (h : x * y = 1)
    (j : Fin (scalar i x y h).value.n) :
    (scalar i x y h).value.X j = direction i 2 x := by
  revert j
  rw [value_eq]
  intro j
  change direction (permutation i 0) (permutation i 1) x = _
  rw [permutation_zero, permutation_one i hi]

theorem scalar_Y (i : Fin 5) (hi : i ≠ 2) (x y : ℂ) (h : x * y = 1)
    (j : Fin (scalar i x y h).value.n) :
    (scalar i x y h).value.Y j = direction i 2 y := by
  revert j
  rw [value_eq]
  intro j
  change direction (permutation i 0) (permutation i 1) y = _
  rw [permutation_zero, permutation_one i hi]

end SquareMeasurement

end B0189.Incidence.MeasurementRow

end
