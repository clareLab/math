module

public import B0189.Incidence.TetrahedronRows

@[expose] public section

noncomputable section

namespace B0189.Incidence.MeasurementRow

open Matrix PlaneConfiguration
open scoped Classical

def Fixed (t : MeasurementRow) (v : Vector) := ∀ i, t.X i = v ∧ t.Y i = v

def simple (v : Vector) :=
  if h : v ⬝ᵥ v ≠ 0 then deterministic v v h else axis 0

theorem fixed_simple {v : Vector} (h : v ⬝ᵥ v ≠ 0) : (simple v).Fixed v := by
  rw [simple, dite_eq_left h]
  exact fun _ => ⟨rfl, rfl⟩

theorem Fixed.disjoint {t u : MeasurementRow} {v w : Vector}
    (h : t.Fixed v) (g : u.Fixed w) (he : v ⬝ᵥ w = 0) : t.Disjoint u := by
  intro i j _
  rw [(h i).1, (h i).2, (g j).1, (g j).2, dotProduct_comm w, he]
  exact ⟨rfl, rfl⟩

theorem Fixed.axis {t : MeasurementRow} {v : Vector} (h : t.Fixed v)
    (i : Fin 5) (hv : v i = 0) : (axis i).Disjoint t := by
  apply disjoint_axis
  intro j
  rw [(h j).1, (h j).2, hv]
  exact ⟨rfl, rfl⟩

theorem ProjectiveRows.image {I : Type} [Fintype I] (f : I → MeasurementRow)
    {n : ℕ} (hp : ∀ i, (f i).Projective) (hn : ∀ i, (f i).n ≤ n + 1) :
    ProjectiveRows (Finset.univ.image f) (Fintype.card I) (Fintype.card I * n) := by
  refine ⟨Bounds.image _ _ (by simp) (fun i _ => hn i), ?_⟩
  intro t ht
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
  exact hp _

def directionVector (x : Fin 5 × Fin 5) (k : Fin 3) : Vector :=
  ![basis x.1 + basis x.2, basis x.1 - basis x.2, basis x.1 + basis x.2 - basis 2] k

def directionRows :=
  Finset.univ.image (fun x : (Fin 5 × Fin 5) × Fin 3 => simple (directionVector x.1 x.2))

theorem direction_bounds : ProjectiveRows directionRows 75 0 := by
  unfold directionRows
  have hp (v) : (simple v).Projective := by
    unfold simple
    split <;> exact fun _ => IsIdempotentElem.one
  have hn (v) : (simple v).n ≤ 0 + 1 := by
    unfold simple
    split <;> exact le_rfl
  simpa using ProjectiveRows.image
    (fun x : (Fin 5 × Fin 5) × Fin 3 => simple (directionVector x.1 x.2))
    (fun _ => hp _) (fun _ => hn _)

variable {s : Finset MeasurementRow} (hs : frameDataRows ⊆ s) (hd : directionRows ⊆ s)

def directionAt (i j : Fin 5) (k : Fin 3) : s :=
  ⟨simple (directionVector (i, j) k),
    hd (Finset.mem_image.mpr ⟨((i, j), k), Finset.mem_univ _, rfl⟩)⟩

theorem fixed_plus {i : Fin 5} (hi : i ≠ 2) :
    (plusPoint hs i).val.Fixed (basis i + basis 2) := by
  intro j
  have hx := SquareMeasurement.scalar_X i hi 1 1 (one_mul _) j
  have hy := SquareMeasurement.scalar_Y i hi 1 1 (one_mul _) j
  rw [direction, one_smul] at hx hy
  exact ⟨hx, hy⟩

theorem fixed_sum {i j : Fin 5} (h : i ≠ j) :
    (directionAt hd i j 0).val.Fixed (basis i + basis j) := by
  apply fixed_simple (v := basis i + basis j)
  rw [add_dotProduct, basis_left, basis_left]
  norm_num [basis, h, h.symm]

theorem fixed_difference {i j : Fin 5} (h : i ≠ j) :
    (directionAt hd i j 1).val.Fixed (basis i - basis j) := by
  apply fixed_simple (v := basis i - basis j)
  rw [sub_dotProduct, basis_left, basis_left]
  norm_num [basis, h, h.symm]

theorem fixed_normal {i j : Fin 5} (h : i ≠ j) (hi : i ≠ 2) (hj : j ≠ 2) :
    (directionAt hd i j 2).val.Fixed (basis i + basis j - basis 2) := by
  apply fixed_simple (v := basis i + basis j - basis 2)
  rw [sub_dotProduct, add_dotProduct, basis_left, basis_left, basis_left]
  norm_num [basis, h, h.symm, hi, hi.symm, hj, hj.symm]

end B0189.Incidence.MeasurementRow

end
