module

public import B0189.Incidence.SignMeasurements

@[expose] public section

noncomputable section

namespace B0189.Incidence.MeasurementRow.Resolution

open Matrix
open scoped Classical ComplexOrder

abbrev Scalar (n : ℕ) := (Fin n → ℂ) × (Fin n → ℂ)

variable {n : ℕ}

def Nonnegative (x : Scalar n) := ∀ i, 0 ≤ x.1 i * x.2 i

theorem zero_nonnegative : Nonnegative (0 : Scalar n) := by
  intro i
  simp

theorem one_nonnegative : Nonnegative (1 : Scalar n) := by
  intro i
  simp

theorem Nonnegative.neg {x : Scalar n} (h : Nonnegative x) : Nonnegative (-x) := by
  intro i
  simpa using h i

theorem Nonnegative.swap {x : Scalar n} (h : Nonnegative x) : Nonnegative x.swap := by
  intro i
  rw [Prod.fst_swap, Prod.snd_swap, mul_comm]
  exact h i

def triple (a b c : Fin n → ℂ) (i : Fin n) : Vector := ![a i, b i, c i, 0, 0]

variable (p : Resolution n)

def Point (t : MeasurementRow) (a b c : Scalar n) :=
  p.Represents t (triple a.1 b.1 c.1) (triple a.2 b.2 c.2)

variable {p} {t u : MeasurementRow} {a b c d e f : Scalar n}

theorem Point.disjoint (h : p.Point t a b c) (k : p.Point u d e f)
    (h₁ : ∀ i, p.effect i ≠ 0 → a.1 i * d.2 i + b.1 i * e.2 i + c.1 i * f.2 i = 0)
    (h₂ : ∀ i, p.effect i ≠ 0 → d.1 i * a.2 i + e.1 i * b.2 i + f.1 i * c.2 i = 0) :
    t.Disjoint u := by
  apply Represents.disjoint h k
  intro i hi
  simpa [dotProduct, triple, Fin.sum_univ_succ, add_assoc] using And.intro (h₁ i hi) (h₂ i hi)

theorem Point.axis (h : p.Point t a b c) (j : Fin 5)
    (h₁ : ∀ i, triple a.1 b.1 c.1 i j = 0) (h₂ : ∀ i, triple a.2 b.2 c.2 i j = 0) :
    (axis j).Disjoint t := by
  apply (p.represents_axis j).disjoint h
  intro i _
  rw [basis_left, basis_right, h₁, h₂]
  exact ⟨rfl, rfl⟩

theorem Point.supported {s : Finset MeasurementRow} {hs : frameDataRows ⊆ s}
    {v : s} (h : p.Point v.val a b c) : (plane hs).Supported v :=
  ⟨h.axis 3 (fun _ => rfl) (fun _ => rfl), h.axis 4 (fun _ => rfl) (fun _ => rfl)⟩

def rowOf (p : Resolution n) (a b c : Scalar n) : MeasurementRow :=
  if h : ∀ i, triple a.1 b.1 c.1 i ⬝ᵥ triple a.2 b.2 c.2 i ≠ 0 then
    p.row _ _ h
  else axis 0

theorem rowOf_projective (p : Resolution n) (a b c : Scalar n) :
    (p.rowOf a b c).Projective := by
  unfold rowOf
  split
  · exact p.projective _ _ _
  · exact axis_projective _

theorem rowOf_count (p : Resolution n) (a b c : Scalar n) (hn : 0 < n) :
    (p.rowOf a b c).n ≤ n := by
  unfold rowOf
  split
  · exact le_rfl
  · exact hn

theorem point_rowOf (p : Resolution n) (ha : Nonnegative a) (hb : Nonnegative b)
    (hc : Nonnegative c) (hu : a = 1 ∨ b = 1 ∨ c = 1 ∨ a = -1 ∨ b = -1 ∨ c = -1) :
    p.Point (p.rowOf a b c) a b c := by
  have ht (i) : triple a.1 b.1 c.1 i ⬝ᵥ triple a.2 b.2 c.2 i ≠ 0 := by
    apply ne_of_gt
    simp [dotProduct, triple, Fin.sum_univ_succ]
    have h₁ := ha i
    have h₂ := hb i
    have h₃ := hc i
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;>
      first
      | exact add_pos_of_pos_of_nonneg one_pos (add_nonneg h₂ h₃)
      | exact add_pos_of_nonneg_of_pos h₁ (add_pos_of_pos_of_nonneg one_pos h₃)
      | exact add_pos_of_nonneg_of_pos h₁ (add_pos_of_nonneg_of_pos h₂ one_pos)
  rw [rowOf, dite_eq_left ht]
  exact p.represents _ _ _

end B0189.Incidence.MeasurementRow.Resolution

end
