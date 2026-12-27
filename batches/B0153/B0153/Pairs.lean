module

public import B0153.Cardinality
public import B0153.Statements.Main
public import B0078.Pairs.Shift

@[expose] public section

open Module Matrix

namespace B0078

noncomputable section

theorem _root_.B0153.shiftedPairsAgreeOnTestFamilies :
    B0153.Statements.ShiftedPairsAgreeOnTestFamilies := by
  intro ι t T U hU hι
  obtain ⟨c, hcU, hc⟩ := B0153.exists_mem_forall_notMem hU hι
    (fun l => ⋃ j : Fin 4, (fun x => x - ((j : ℕ) : ℂ)) '' {x | ((T l 0).charpoly).IsRoot x})
    (fun l => Set.finite_iUnion fun _ =>
      (Polynomial.finite_setOfPred_isRoot (Matrix.charpoly_monic (T l 0)).ne_zero).image _)
  have hdet : ∀ l (j : Fin 4), (scalar (Fin (t l)) (((j : ℕ) : ℂ) + c) - T l 0).det ≠ 0 := by
    intro l j h
    refine hc l (Set.mem_iUnion.mpr ⟨j, ((j : ℕ) : ℂ) + c, ?_, add_sub_cancel_left _ _⟩)
    show ((T l 0).charpoly).IsRoot (((j : ℕ) : ℂ) + c)
    rw [Polynomial.IsRoot, Matrix.eval_charpoly]
    exact h
  obtain ⟨Rin, Rout, Rpen, Rdeg⟩ := pairsHomOrderWithoutStableDegeneration
  refine ⟨c, hcU, fun X => ?_, fun X => ?_, fun S => ?_, fun l => ?_, fun k hk {z} Z => ?_⟩
  · rw [Pair.hom_shift_right, Pair.hom_shift_right]
    exact Rin _
  · rw [Pair.hom_shift_left, Pair.hom_shift_left]
    exact Rout _
  · rw [Pair.pencil_shift, Pair.pencil_shift]
    exact Rpen _
  · obtain ⟨hA1, hA2⟩ := hom_shift_eq_bot (T l) c A rfl (hdet l)
    obtain ⟨hB1, hB2⟩ := hom_shift_eq_bot (T l) c B B_zero (hdet l)
    rw [hA1, hA2, hB1, hB2]
    simp only [finrank_bot, and_self]
  · obtain ⟨Z', rfl⟩ : ∃ Z' : Pair ℂ z, Z = Z'.shift c :=
      ⟨Z.shift (-c), (Pair.shift_neg_shift c Z).symm⟩
    intro h
    rw [← Pair.copies_shift, ← Pair.copies_shift, ← Pair.sum_shift, ← Pair.sum_shift] at h
    have h2 := Pair.degenerates_shift (-c) h
    rw [Pair.shift_shift_neg, Pair.shift_shift_neg] at h2
    exact Rdeg k hk Z' h2

end

end B0078
