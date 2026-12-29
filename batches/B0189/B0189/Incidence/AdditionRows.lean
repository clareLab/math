module

public import B0189.Incidence.PlaneLines

@[expose] public section

noncomputable section

namespace B0189.Incidence.MeasurementRow.Resolution

open PlaneConfiguration

variable {n : ℕ} {p : Resolution n} {s : Finset MeasurementRow}
  {hs : frameDataRows ⊆ s} {J : Type} {v : J → s}
  {a b : Scalar n} {A B : s} {u w : Expression J}

def additionRows (a b : Scalar n) : Fin 7 → Coordinates n :=
  ![(0, b, 1), (a, b, 1), (a + b, 0, 1), (1, 1, -b.swap),
    (1, 0, -a.swap), (0, 1, -b.swap), (1, 1, -(a + b).swap)]

theorem addition (ha : Nonnegative a) (hb : Nonnegative b) (hc : Nonnegative (a + b))
    (h : p.rows (additionRows a b) ⊆ s)
    (hu : (plane hs).Represents v u A) (hw : (plane hs).Represents v w B)
    (hA : p.Point A.val a 0 1) (hB : p.Point B.val b 0 1) :
    ∃ M : s, (plane hs).Represents v (.add u w) M ∧ p.Point M.val (a + b) 0 1 := by
  let t := atIndex h
  have hy : p.Point (t 0).val 0 b 1 :=
    p.point_rowOf zero_nonnegative hb one_nonnegative (.inr (.inr (.inl rfl)))
  have ht : p.Point (t 1).val a b 1 :=
    p.point_rowOf ha hb one_nonnegative (.inr (.inr (.inl rfl)))
  have hm : p.Point (t 2).val (a + b) 0 1 :=
    p.point_rowOf hc zero_nonnegative one_nonnegative (.inr (.inr (.inl rfl)))
  have hn : p.Point (t 3).val 1 1 (-b.swap) :=
    p.point_rowOf one_nonnegative one_nonnegative hb.swap.neg (.inl rfl)
  have hx : p.Point (t 4).val 1 0 (-a.swap) :=
    p.point_rowOf one_nonnegative zero_nonnegative ha.swap.neg (.inl rfl)
  have hz : p.Point (t 5).val 0 1 (-b.swap) :=
    p.point_rowOf zero_nonnegative one_nonnegative hb.swap.neg (.inr (.inl rfl))
  have hl : p.Point (t 6).val 1 1 (-(a + b).swap) :=
    p.point_rowOf one_nonnegative one_nonnegative hc.swap.neg (.inl rfl)
  refine ⟨t 2, .add (Y := t 0) (T := t 1) hu hw
    ⟨hy.supported, t 3, hn.supported, ?_, ?_, ?_⟩
    (hy.axis 0 (fun _ => rfl) (fun _ => rfl))
    ⟨ht.supported, t 4, hx.supported, ?_, ?_, ?_⟩
    ⟨ht.supported, t 5, hz.supported, ?_, ?_, ?_⟩
    ⟨hm.supported, t 6, hl.supported, ?_, ?_, ?_⟩
    (hm.axis 1 (fun _ => rfl) (fun _ => rfl)), hm⟩
  · apply hn.disjoint (p.direction_point hs) <;> simp
  · apply hn.disjoint hB <;> simp
  · apply hn.disjoint hy <;> simp
  · apply hx.disjoint hA <;> simp
  · apply hx.disjoint (p.vertical_point hs) <;> simp
  · apply hx.disjoint ht <;> simp
  · apply hz.disjoint hy <;> simp
  · apply hz.disjoint (p.horizontal_point hs) <;> simp
  · apply hz.disjoint ht <;> simp
  · apply hl.disjoint (p.direction_point hs) <;> simp
  · apply hl.disjoint ht <;> simp
  · apply hl.disjoint hm <;> simp

end B0189.Incidence.MeasurementRow.Resolution

end
