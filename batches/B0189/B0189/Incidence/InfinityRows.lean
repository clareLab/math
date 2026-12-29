module

public import B0189.Incidence.AxisTransport

@[expose] public section

noncomputable section

namespace B0189.Incidence.MeasurementRow.Resolution

open Matrix PlaneConfiguration
open scoped ComplexOrder

variable {n : ℕ} {a b : Scalar n} {p : Resolution n} {s : Finset MeasurementRow}

theorem Regular.horizontal (ha : Nonnegative a) : Regular a 1 :=
  ⟨ha, one_nonnegative, fun l => add_pos_of_nonneg_of_pos (ha l) (by simp)⟩

theorem Regular.direction (h : Regular a b) (p : Resolution n) :
    p.Point (p.rowOf a b 0) a b 0 := by
  have he : ∀ i, triple a.1 b.1 (0 : Scalar n).1 i ⬝ᵥ
      triple a.2 b.2 (0 : Scalar n).2 i ≠ 0 := by
    intro i
    simpa [dotProduct, triple, Fin.sum_univ_succ] using (h.positive i).ne'
  rw [rowOf, dite_eq_left he]
  exact p.represents _ _ _

theorem Regular.normal (h : Regular a b) : Regular b.swap (-a.swap) := by
  refine ⟨h.right.swap, h.left.swap.neg, ?_⟩
  intro l
  simp only [Prod.fst_swap, Prod.snd_swap, Prod.fst_neg, Prod.snd_neg, Pi.neg_apply,
    neg_mul_neg]
  rw [mul_comm, mul_comm (a.2 l)]
  exact h.swap.positive l

def infinityRows (a b : Scalar n) : Fin 5 → Coordinates n :=
  ![(a, b, 1), (a, b, 0), (1, 0, -a.swap), (0, 1, -b.swap), (b.swap, -a.swap, 0)]

theorem infinity (hs : frameDataRows ⊆ s) (h : Regular a b)
    (hr : p.rows (infinityRows a b) ⊆ s)
    {A B : s} (ha : p.Point A.val a 0 1) (hb : p.Point B.val 0 b 1) :
    ∃ T M : s, (plane hs).Collinear A ((plane hs).axis 1) T ∧
      (plane hs).Collinear B ((plane hs).axis 0) T ∧
      (plane hs).Collinear ((plane hs).axis 2) T M ∧
      Restricted s ((plane hs).axis 2) M ∧ p.Pair M.val 0 1 a b := by
  let t := atIndex hr
  have ht : p.Point (t 0).val a b 1 :=
    p.point_rowOf h.left h.right one_nonnegative (.inr (.inr (.inl rfl)))
  have hm : p.Point (t 1).val a b 0 := h.direction p
  have hx : p.Point (t 2).val 1 0 (-a.swap) :=
    p.point_rowOf one_nonnegative zero_nonnegative h.left.swap.neg (.inl rfl)
  have hy : p.Point (t 3).val 0 1 (-b.swap) :=
    p.point_rowOf zero_nonnegative one_nonnegative h.right.swap.neg (.inr (.inl rfl))
  have hz : p.Point (t 4).val b.swap (-a.swap) 0 := h.normal.direction p
  refine ⟨t 0, t 1, ⟨ht.supported, t 2, hx.supported, ?_, ?_, ?_⟩,
    ⟨ht.supported, t 3, hy.supported, ?_, ?_, ?_⟩,
    ⟨hm.supported, t 4, hz.supported, ?_, ?_, ?_⟩,
    hm.axis 2 (fun _ => rfl) (fun _ => rfl), hm.pair⟩
  · apply hx.disjoint ha <;> simp
  · apply hx.disjoint (p.vertical_point hs) <;> simp
  · apply hx.disjoint ht <;> simp
  · apply hy.disjoint hb <;> simp
  · apply hy.disjoint (p.horizontal_point hs) <;> simp
  · apply hy.disjoint ht <;> simp
  · apply hz.disjoint (p.origin_point hs) <;> simp
  · apply hz.disjoint ht <;> simp [mul_comm]
  · apply hz.disjoint hm <;> simp [mul_comm]

end B0189.Incidence.MeasurementRow.Resolution

end
