module

public import B0189.Incidence.MeasurementTable

@[expose] public section

noncomputable section

namespace B0189.Incidence.MeasurementTable

open Statements Matrix PlaneConfiguration
open scoped ComplexOrder Classical

variable {I L : Type} [Fintype L] (t : MeasurementTable I L)

def pad (r s : ℕ) : MeasurementTable (I ⊕ Fin r) (L ⊕ Fin r ⊕ Fin s) where
  row := Sum.elim (fun i => .inl (t.row i)) (Sum.elim Sum.inr fun _ => .inl t.exceptional)
  effect := Sum.elim t.effect (Sum.elim (fun _ => 1) (fun _ => 0))
  positive := by
    rintro (i | i | i)
    · exact t.positive _
    · exact PosSemidef.one
    · exact PosSemidef.zero
  total := by
    rintro (v | v)
    · simp [Fintype.sum_sum_type, t.total]
    · simp [Fintype.sum_sum_type]
  X := Sum.elim t.X (fun _ => t.X (t.axis 0))
  Y := Sum.elim t.Y (fun _ => t.Y (t.axis 0))
  diagonal := by
    rintro (i | i)
    · exact t.diagonal i
    · exact t.diagonal (t.axis 0)
  axis := fun i => Sum.inl (t.axis i)
  off := t.off
  exceptional := .inl t.exceptional
  projective := by
    rintro (i | i | i) h
    · exact t.projective i (fun he => h (congrArg Sum.inl he))
    · exact IsIdempotentElem.one
    · exact IsIdempotentElem.zero
  outcome := ⟨fun i => Sum.inl (t.outcome i), fun _ _ h => t.outcome.injective (Sum.inl.inj h)⟩
  support := by
    rintro (i | i | i)
    · change (Sum.inl (t.row i) = (Sum.inl t.exceptional : I ⊕ Fin r) ∧ t.effect i ≠ 0) ↔
        ∃ y, (Sum.inl (t.outcome y) : L ⊕ Fin r ⊕ Fin s) = Sum.inl i
      simpa [Set.mem_range] using t.support i
    · simp [Set.mem_range]
    · simp [Set.mem_range]
  square := t.square

theorem pad_disjoint (r s : ℕ) {v w : I} (h : t.Disjoint v w) :
    (t.pad r s).Disjoint (.inl v) (.inl w) := by
  refine ⟨fun e => h.1 (Sum.inl.inj e), ?_⟩
  rintro (i | i | i) (j | j | j) hi hj he <;> simp [pad] at hi hj he
  exact h.2 _ _ hi hj he

theorem separation_of_le [Fintype I] {ι J : Type} {D : ι → ι → Prop}
    {c : PlaneConfiguration D} (a : Configuration c J) (u : ι → I)
    (hu : ∀ i j, D i j → t.Disjoint (u i) (u j)) (hi : Fintype.card I ≤ 9630)
    (hl : Fintype.card L + 9630 ≤ Fintype.card I + 27494) :
    HaemersSeparation ∧ SpectrumSeparation ∧ IndependenceSeparation ∧ CapacitySeparation := by
  let r := 9630 - Fintype.card I
  let s := 27494 - (Fintype.card L + r)
  apply (t.pad r s).separation a (Sum.inl ∘ u) (fun i j h => t.pad_disjoint r s (hu i j h))
  · simp only [Fintype.card_sum, Fintype.card_fin, r]
    omega
  · simp only [Fintype.card_sum, Fintype.card_fin, s, r]
    omega

end B0189.Incidence.MeasurementTable

end
