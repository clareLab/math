module

public import B0189.Incidence.AdaptedDirections

@[expose] public section

noncomputable section

namespace B0189.Incidence.MeasurementRow.Resolution

open Matrix PlaneConfiguration
open scoped Classical ComplexOrder

variable {n : ℕ} (p : Resolution n)

def vectorRow (X Y : Fin n → Vector) : MeasurementRow :=
  if h : ∀ i, X i ⬝ᵥ Y i ≠ 0 then p.row X Y h else axis 0

theorem vectorRow_projective (X Y : Fin n → Vector) : (p.vectorRow X Y).Projective := by
  unfold vectorRow
  split
  · exact p.projective _ _ _
  · exact axis_projective _

theorem vectorRow_count (X Y : Fin n → Vector) (hn : 0 < n) :
    (p.vectorRow X Y).n ≤ n := by
  unfold vectorRow
  split
  · exact le_rfl
  · exact hn

theorem vectorRow_represents (X Y : Fin n → Vector) (h : ∀ i, X i ⬝ᵥ Y i ≠ 0) :
    p.Represents (p.vectorRow X Y) X Y := by
  rw [vectorRow, dite_eq_left h]
  exact p.represents _ _ _

def vector (i j : Fin 5) (x y : Fin n → ℂ) (l : Fin n) : Vector :=
  x l • basis i + y l • basis j

def normal (i j k : Fin 5) (x y : Fin n → ℂ) (l : Fin n) : Vector :=
  y l • (basis i + basis k) - x l • basis j

def pair (i j : Fin 5) (a b : Scalar n) :=
  p.vectorRow (vector i j a.1 b.1) (vector i j a.2 b.2)

def line (i j k : Fin 5) (a b : Scalar n) :=
  p.vectorRow (normal i j k a.2 b.2) (normal i j k a.1 b.1)

def Pair (t : MeasurementRow) (i j : Fin 5) (a b : Scalar n) :=
  p.Represents t (vector i j a.1 b.1) (vector i j a.2 b.2)

structure Regular (a b : Scalar n) : Prop where
  left : Nonnegative a
  right : Nonnegative b
  positive : ∀ l, 0 < a.1 l * a.2 l + b.1 l * b.2 l

variable {p} {a b : Scalar n} {i j k : Fin 5}

theorem Regular.swap (h : Regular a b) : Regular b a :=
  ⟨h.right, h.left, fun l => by rw [add_comm]; exact h.positive l⟩

theorem Regular.pair (h : Regular a b) (p : Resolution n) (hij : i ≠ j) :
    p.Pair (p.pair i j a b) i j a b := by
  apply vectorRow_represents
  intro l
  rw [vector, add_dotProduct, smul_dotProduct, smul_dotProduct, basis_left, basis_left]
  simpa [vector, basis, hij, hij.symm] using (h.positive l).ne'

theorem Regular.line (h : Regular a b) (p : Resolution n) (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) :
    p.Represents (p.line i j k a b) (normal i j k a.2 b.2) (normal i j k a.1 b.1) := by
  apply vectorRow_represents
  intro l
  have he : normal i j k a.2 b.2 l ⬝ᵥ normal i j k a.1 b.1 l =
      a.1 l * a.2 l + b.1 l * b.2 l + b.1 l * b.2 l := by
    rw [normal, sub_dotProduct, smul_dotProduct, smul_dotProduct, add_dotProduct,
      basis_left, basis_left, basis_left]
    simp [normal, basis, hij, hik, hjk, hij.symm, hik.symm, hjk.symm]
    ring
  rw [he]
  exact (add_pos_of_pos_of_nonneg (h.positive l) (h.right l)).ne'

theorem Pair.swap {t : MeasurementRow} (h : p.Pair t i j a b) : p.Pair t j i b a := by
  intro l r e
  obtain ⟨x, y, hx, hy⟩ := h l r e
  exact ⟨x, y, by rw [hx, vector, vector, add_comm], by rw [hy, vector, vector, add_comm]⟩

theorem Pair.axis {t : MeasurementRow} (h : p.Pair t i j a b) (hi : k ≠ i) (hj : k ≠ j) :
    (axis k).Disjoint t := by
  apply (p.represents_axis k).disjoint h
  intro l _
  rw [basis_left, basis_right]
  simp [vector, basis, hi.symm, hj.symm]

end B0189.Incidence.MeasurementRow.Resolution

end
