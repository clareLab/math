module

public import B0189.Incidence.AdditionRows

@[expose] public section

noncomputable section

namespace B0189.Incidence.MeasurementRow.Resolution

open PlaneConfiguration

variable {n : ℕ} {p : Resolution n} {s : Finset MeasurementRow}
  {hs : frameDataRows ⊆ s} {J : Type} {v : J → s}
  {a b : Scalar n} {A B : s} {u w : Expression J}

def multiplicationRows (a b : Scalar n) : Fin 6 → Coordinates n :=
  ![(0, b, 1), (a, -1, 0), (a * b, 0, 1), (1, 1, -b.swap),
    (1, a.swap, -a.swap), (1, a.swap, -(a * b).swap)]

theorem multiplication (ha : Nonnegative a) (hb : Nonnegative b) (hc : Nonnegative (a * b))
    (h : p.rows (multiplicationRows a b) ⊆ s)
    (hu : (plane hs).Represents v u A) (hw : (plane hs).Represents v w B)
    (hA : p.Point A.val a 0 1) (hB : p.Point B.val b 0 1) :
    ∃ M : s, (plane hs).Represents v (.mul u w) M ∧ p.Point M.val (a * b) 0 1 := by
  let t := atIndex h
  have hy : p.Point (t 0).val 0 b 1 :=
    p.point_rowOf zero_nonnegative hb one_nonnegative (.inr (.inr (.inl rfl)))
  have ht : p.Point (t 1).val a (-1) 0 :=
    p.point_rowOf ha one_nonnegative.neg zero_nonnegative (.inr (.inr (.inr (.inr (.inl rfl)))))
  have hm : p.Point (t 2).val (a * b) 0 1 :=
    p.point_rowOf hc zero_nonnegative one_nonnegative (.inr (.inr (.inl rfl)))
  have hn : p.Point (t 3).val 1 1 (-b.swap) :=
    p.point_rowOf one_nonnegative one_nonnegative hb.swap.neg (.inl rfl)
  have hx : p.Point (t 4).val 1 a.swap (-a.swap) :=
    p.point_rowOf one_nonnegative ha.swap ha.swap.neg (.inl rfl)
  have hl : p.Point (t 5).val 1 a.swap (-(a * b).swap) :=
    p.point_rowOf one_nonnegative ha.swap hc.swap.neg (.inl rfl)
  refine ⟨t 2, .mul (Y := t 0) (T := t 1) hu hw
    ⟨hy.supported, t 3, hn.supported, ?_, ?_, ?_⟩
    (hy.axis 0 (fun _ => rfl) (fun _ => rfl))
    ⟨ht.supported, t 4, hx.supported, ?_, ?_, ?_⟩
    (ht.axis 2 (fun _ => rfl) (fun _ => rfl))
    ⟨hm.supported, t 5, hl.supported, ?_, ?_, ?_⟩
    (hm.axis 1 (fun _ => rfl) (fun _ => rfl)), hm⟩
  · apply hn.disjoint (p.direction_point hs) <;> simp
  · apply hn.disjoint hB <;> simp
  · apply hn.disjoint hy <;> simp
  · apply hx.disjoint hA <;> simp
  · apply hx.disjoint (p.unit_point hs) <;> simp
  · apply hx.disjoint ht <;> simp
  · apply hl.disjoint ht <;> simp
  · apply hl.disjoint hy <;> simp [mul_comm]
  · apply hl.disjoint hm <;> simp

def equalityRows (a : Scalar n) : Fin 1 → Coordinates n := fun _ => (1, 0, -a.swap)

theorem equality (ha : Nonnegative a)
    (he : ∀ i, p.effect i ≠ 0 → a.1 i = b.1 i ∧ a.2 i = b.2 i)
    (h : p.rows (equalityRows a) ⊆ s)
    (hu : (plane hs).Represents v u A) (hw : (plane hs).Represents v w B)
    (hA : p.Point A.val a 0 1) (hB : p.Point B.val b 0 1) :
    (plane hs).Equality v u w := by
  have hn : p.Point (atIndex h 0).val 1 0 (-a.swap) :=
    p.point_rowOf one_nonnegative zero_nonnegative ha.swap.neg (.inl rfl)
  refine ⟨A, B, hu, hw, hB.supported, atIndex h 0, hn.supported, ?_, ?_, ?_⟩
  · apply hn.disjoint hA <;> simp
  · apply hn.disjoint (p.vertical_point hs) <;> simp
  · apply hn.disjoint hB <;> intro i hi <;> simp [(he i hi).1, (he i hi).2]

end B0189.Incidence.MeasurementRow.Resolution

end
