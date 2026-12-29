module

public import B0189.Incidence.CommutingSigns

@[expose] public section

noncomputable section

namespace B0189.Incidence.MeasurementRow.SignMeasurements

open Matrix PlaneConfiguration Resolution
open scoped Classical ComplexOrder

variable {J : Type} [Fintype J] (a : SignMeasurements J)

def Realization (k l : ℕ) (F : ∀ {s : Finset MeasurementRow}, a.rows ⊆ s → Prop) : Prop :=
  ∃ r : Finset MeasurementRow, ProjectiveRows r k l ∧
    ∀ {s : Finset MeasurementRow} (h : a.rows ⊆ s), r ⊆ s → F h

namespace Realization

variable {a} {k l m n : ℕ} {F G : ∀ {s : Finset MeasurementRow}, a.rows ⊆ s → Prop}

theorem and (hf : a.Realization k l F) (hg : a.Realization m n G) :
    a.Realization (k + m) (l + n) (fun h => F h ∧ G h) := by
  obtain ⟨r, hr, er⟩ := hf
  obtain ⟨t, ht, et⟩ := hg
  refine ⟨r ∪ t, hr.union ht, ?_⟩
  intro s h hs
  obtain ⟨hu, hv⟩ := Finset.union_subset_iff.mp hs
  exact ⟨er h hu, et h hv⟩

theorem imp (hf : a.Realization k l F)
    (e : ∀ {s : Finset MeasurementRow} (h : a.rows ⊆ s), F h → G h) :
    a.Realization k l G := by
  obtain ⟨r, hr, er⟩ := hf
  exact ⟨r, hr, fun h hs => e h (er h hs)⟩

theorem all {I : Type} [Fintype I] (P : I → ∀ {s : Finset MeasurementRow}, a.rows ⊆ s → Prop)
    (e : ∀ i, a.Realization k l (P i)) :
    a.Realization (Fintype.card I * k) (Fintype.card I * l) (fun h => ∀ i, P i h) := by
  unfold Realization at e
  choose r hr er using e
  refine ⟨Finset.univ.biUnion r, ProjectiveRows.biUnion r hr, ?_⟩
  intro s h hs i
  exact er i h (fun _ hx => hs (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩))

end Realization

variable {i j k : J}

theorem zero_product_rows (hij : a.P i * a.P j = 0) (hji : a.P j * a.P i = 0) :
    a.Realization 33 99 (fun h => ZeroProduct (a.system h) i j) := by
  obtain ⟨p, hi, hj⟩ := a.pair (hij.trans hji.symm)
  apply a.equation
  apply ((a.joint_twice hi).mul (a.joint_twice hj)).equation (a.joint_zero p) (by decide)
  simp [two_mul, add_mul, mul_add, hij]

theorem split_rows (hij : a.P i * a.P j = 0) (hji : a.P j * a.P i = 0)
    (he : a.P i + a.P j = a.P k) :
    a.Realization 113 527 (fun h => Split (a.system h) i j k) := by
  have hik : a.P i * a.P k = a.P k * a.P i := by
    rw [← he, mul_add, add_mul, hij, hji]
  have hjk : a.P j * a.P k = a.P k * a.P j := by
    rw [← he, mul_add, add_mul, hij, hji]
  obtain ⟨p, hi, hj, hk⟩ := a.three (hij.trans hji.symm) hik hjk
  have hs := ((a.joint_twice hi).add (a.joint_twice hj)).equation
    (a.joint_twice hk) (by decide) (by rw [← mul_add, he])
  have hf := (a.zero_product_rows hij hji).and (a.zero_product_rows hji hij)
  have hg : a.Realization 47 329 (fun h => (a.system h).Equation
      (.add (twiceTerm i) (twiceTerm j)) (twiceTerm k)) := by
    apply a.equation
    simpa [Resolution.length, twiceTerm, signTerm, variableTerm] using hs
  exact (hf.and hg).imp fun _ h => ⟨h.1.1, h.1.2, h.2⟩

theorem commutation_rows (hij : a.P i * a.P j = a.P j * a.P i) :
    a.Realization 13 39 (fun h => Commutation (a.system h) i j) := by
  obtain ⟨p, hi, hj⟩ := a.pair hij
  have x := a.joint_sign hi
  have y := a.joint_sign hj
  apply a.equation
  apply (x.mul y).equation (y.mul x) (by decide)
  simp only [sign, two_mul, sub_mul, mul_sub, mul_add, add_mul, one_mul, mul_one, hij]
  abel

end B0189.Incidence.MeasurementRow.SignMeasurements

end
