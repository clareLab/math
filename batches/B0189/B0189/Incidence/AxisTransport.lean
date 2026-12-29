module

public import B0189.Incidence.AxisRows

@[expose] public section

noncomputable section

namespace B0189.Incidence.MeasurementRow.Resolution

open Matrix PlaneConfiguration
open scoped Classical ComplexOrder

variable {n : ℕ} (p : Resolution n) (a b : Scalar n)

def transportRows := p.axisRows a b ∪ p.axisRows b a

theorem transport_bounds (hn : 0 < n) :
    ProjectiveRows (p.transportRows a b) 300 (300 * (n - 1)) := by
  have h := (p.axis_bounds a b hn).union (p.axis_bounds b a hn)
  rw [← Nat.add_mul] at h
  exact h

variable {p a b} {i j k l : Fin 5} {s : Finset MeasurementRow}
  (hs : frameDataRows ⊆ s) (hd : directionRows ⊆ s)

theorem unused_axis : ∀ i j k l : Fin 5, ∃ r, i ≠ r ∧ j ≠ r ∧ k ≠ r ∧ l ≠ r := by
  decide +kernel

include hd in
theorem transport (h : Regular a b) (hr : p.transportRows a b ⊆ s)
    (hij : i ≠ j) (hkl : k ≠ l) {v : s} (hv : p.Pair v.val i j a b) :
    ∃ w : s, AxisChange (frameData hs) i j v k l w ∧ p.Pair w.val k l a b := by
  obtain ⟨hu, ht⟩ := Finset.union_subset_iff.mp hr
  obtain ⟨r, hi, hj, hk, hl⟩ := unused_axis i j k l
  obtain ⟨x, ex, hx⟩ := change_first hs hd h hu hij hi hj hv
  obtain ⟨y, ey, hy⟩ : ∃ y : s, AxisChange (frameData hs) r j x r l y ∧
      p.Pair y.val r l a b := by
    by_cases he : j = l
    · subst l
      exact ⟨x, .refl _ _ _, hx⟩
    obtain ⟨z, ez, hz⟩ := change_first hs hd h.swap ht hj he hl.symm hx.swap
    exact ⟨z, .swap ez, hz.swap⟩
  obtain ⟨w, ew, hw⟩ := change_first hs hd h hu hl.symm hk.symm hkl.symm hy
  exact ⟨w, .trans ex (.trans ey ew), hw⟩

theorem Point.pair {t : MeasurementRow} (h : p.Point t a b 0) : p.Pair t 0 1 a b := by
  intro i j he
  obtain ⟨x, y, hx, hy⟩ := h i j he
  refine ⟨x, y, hx.trans ?_, hy.trans ?_⟩ <;> congr 1 <;> funext k <;>
    fin_cases k <;> simp [triple, vector, basis]

theorem Point.horizontal {t : MeasurementRow} (h : p.Point t a 0 1) : p.Pair t 0 2 a 1 := by
  intro i j he
  obtain ⟨x, y, hx, hy⟩ := h i j he
  refine ⟨x, y, hx.trans ?_, hy.trans ?_⟩ <;> congr 1 <;> funext k <;>
    fin_cases k <;> simp [triple, vector, basis]

theorem Pair.vertical {t : MeasurementRow} (h : p.Pair t 1 2 a 1) : p.Point t 0 a 1 := by
  intro i j he
  obtain ⟨x, y, hx, hy⟩ := h i j he
  refine ⟨x, y, hx.trans ?_, hy.trans ?_⟩ <;> congr 1 <;> funext k <;>
    fin_cases k <;> simp [triple, vector, basis]

end B0189.Incidence.MeasurementRow.Resolution

end
