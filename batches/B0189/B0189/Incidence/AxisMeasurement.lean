module

public import B0189.Incidence.Cardinality

@[expose] public section

noncomputable section

namespace B0189.Incidence.MeasurementRow

open Matrix Statements PlaneConfiguration
open scoped ComplexOrder Classical

abbrev Vector := Fin 5 → ℂ

def basis (i : Fin 5) : Vector := fun j => if i = j then 1 else 0

theorem basis_left (i : Fin 5) (v : Vector) : basis i ⬝ᵥ v = v i := by
  simp [basis, dotProduct, ite_mul]

theorem basis_right (i : Fin 5) (v : Vector) : v ⬝ᵥ basis i = v i := by
  simp [basis, dotProduct, mul_ite]

def deterministic (a b : Vector) (h : a ⬝ᵥ b ≠ 0) : MeasurementRow where
  n := 1
  effect _ := 1
  positive _ := PosSemidef.one
  total := by simp
  X _ := a
  Y _ := b
  diagonal _ := h

def axis (i : Fin 5) := deterministic (basis i) (basis i) (by rw [basis_left]; simp [basis])

theorem axis_projective (i : Fin 5) : (axis i).Projective := fun _ => IsIdempotentElem.one

theorem axis_off (i j : Fin 5) (h : i ≠ j) :
    (axis i).X ⟨0, Nat.zero_lt_one⟩ ⬝ᵥ (axis j).Y ⟨0, Nat.zero_lt_one⟩ = 0 := by
  change basis i ⬝ᵥ basis j = 0
  rw [basis_left, basis, ite_eq_right h.symm]

theorem axis_disjoint (i j : Fin 5) (h : i ≠ j) : (axis i).Disjoint (axis j) :=
  fun _ _ _ => ⟨axis_off i j h, axis_off j i h.symm⟩

theorem disjoint_axis (i : Fin 5) (v : MeasurementRow) (h : ∀ j, v.X j i = 0 ∧ v.Y j i = 0) :
    (axis i).Disjoint v := by
  intro _ j _
  change basis i ⬝ᵥ v.Y j = 0 ∧ v.X j ⬝ᵥ basis i = 0
  rw [basis_left, basis_right]
  exact (h j).symm

theorem separation_of_rows (s : Finset MeasurementRow) (hs : Bounds s 9630 17864)
    (x : MeasurementRow) (hx : x ∈ s) (h4 : x.FourOutcomes)
    (hp : ∀ v ∈ s, v ≠ x → v.Projective) (ha : ∀ i, axis i ∈ s)
    {c : PlaneConfiguration (fun a b : s => Disjoint a.val b.val)}
    {J : Type} (b : Configuration c J) :
    HaemersSeparation ∧ SpectrumSeparation ∧ IndependenceSeparation ∧ CapacitySeparation :=
  separation_of_finite_rows s x hx h4 hp axis ha (fun _ => ⟨0, Nat.zero_lt_one⟩)
    axis_off b Subtype.val (fun v => v.property) (fun _ _ h => h) hs.rows hs.extra

end B0189.Incidence.MeasurementRow

end
