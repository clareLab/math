module

public import B0189.Incidence.TransportRows

@[expose] public section

noncomputable section

namespace B0189.Incidence.MeasurementRow.Resolution

open Matrix PlaneConfiguration
open scoped Classical ComplexOrder

variable {n : ℕ} (p : Resolution n) (a b : Scalar n)

def axisRows :=
  Finset.univ.image (fun x : Fin 5 × Fin 5 => p.pair x.1 x.2 a b) ∪
  Finset.univ.image (fun x : Fin 5 × Fin 5 × Fin 5 => p.line x.1 x.2.1 x.2.2 a b)

theorem axis_bounds (hn : 0 < n) :
    ProjectiveRows (p.axisRows a b) 150 (150 * (n - 1)) := by
  have he (X Y) : (p.vectorRow X Y).n ≤ n - 1 + 1 := by
    rw [Nat.sub_add_cancel hn]
    exact p.vectorRow_count _ _ hn
  have u := ProjectiveRows.image (fun x : Fin 5 × Fin 5 => p.pair x.1 x.2 a b)
    (fun _ => p.vectorRow_projective _ _) (fun _ => he _ _)
  have v := ProjectiveRows.image (fun x : Fin 5 × Fin 5 × Fin 5 => p.line x.1 x.2.1 x.2.2 a b)
    (fun _ => p.vectorRow_projective _ _) (fun _ => he _ _)
  have h := u.union v
  rw [← Nat.add_mul] at h
  simpa [axisRows] using h

variable {p a b} {i j k : Fin 5} {s : Finset MeasurementRow}
  (hs : frameDataRows ⊆ s) (hd : directionRows ⊆ s)

theorem line_disjoint (h : Regular a b) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {t : MeasurementRow} (ht : p.Pair t i j a b) :
    (p.line i j k a b).Disjoint t := by
  apply (h.line p hij hik hjk).disjoint ht
  intro l _
  rw [normal, normal, sub_dotProduct, smul_dotProduct, smul_dotProduct, add_dotProduct,
    basis_left, basis_left, basis_left, dotProduct_sub, dotProduct_smul, dotProduct_smul,
    dotProduct_add, basis_right, basis_right, basis_right]
  simp [vector, basis, hij, hik, hjk, hij.symm, mul_comm]

include hd in
theorem change_first (h : Regular a b) (hr : p.axisRows a b ⊆ s)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {v : s} (hv : p.Pair v.val i j a b) :
    ∃ w : s, AxisChange (frameData hs) i j v k j w ∧ p.Pair w.val k j a b := by
  let w : s := ⟨p.pair k j a b, hr (Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨(k, j), Finset.mem_univ _, rfl⟩))⟩
  let u : s := ⟨p.line i j k a b, hr (Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨(i, j, k), Finset.mem_univ _, rfl⟩))⟩
  have hw : p.Pair w.val k j a b := h.pair p hjk.symm
  have hu := h.line p hij hik hjk
  refine ⟨w, .first hij hik hjk (negative_direction hs hd hik)
    ⟨?_, u, ?_, line_disjoint h hij hik hjk hv, ?_, ?_⟩ (hw.axis hik hij), hw⟩
  · intro l hl
    simp at hl
    exact hw.axis hl.2.2 hl.2.1
  · intro l hl
    simp at hl
    apply (p.represents_axis l).disjoint hu
    intro m _
    rw [basis_left, basis_right]
    simp [normal, basis, Ne.symm hl.1, Ne.symm hl.2.1, Ne.symm hl.2.2]
  · have g := fixed_difference hd hik
    have hg : p.Represents (directionAt hd i k 1).val
        (fun _ => basis i - basis k) (fun _ => basis i - basis k) := by
      intro l r _
      exact ⟨1, 1, by rw [one_smul, (g r).1], by rw [one_smul, (g r).2]⟩
    apply hu.disjoint hg
    intro m _
    rw [dotProduct_sub, basis_right, basis_right, sub_dotProduct, basis_left, basis_left]
    simp [normal, basis, hij.symm, hik, hik.symm, hjk]
  · have he : p.line i j k a b = p.line k j i a b := by
      unfold line
      congr 1 <;> funext l <;> simp [normal, add_comm]
    change (p.line i j k a b).Disjoint w.val
    rw [he]
    exact line_disjoint h hjk.symm hik.symm hij.symm hw

end B0189.Incidence.MeasurementRow.Resolution

end
