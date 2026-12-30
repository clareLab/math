module

public import B0193.Algebra.NormDifference

public section

namespace B0193

theorem norm_image : Statements.NormImage := by
  intro p n hp M _ _ _ R D U V
  let B : Submodule R M := ⊥
  have h (hf : Finite (M ⧸ U)) (ht : quotientRank p U < D) :
      Finite (M ⧸ V) ∧ quotientRank p B < D := by
    obtain ⟨hv, he, _⟩ := small_norm_cokernel p n M hf ht
    have : Finite (M ⧸ (B ⊔ V)) := by simpa [B, V] using hv
    have heq : p ^ quotientRank p B = p ^ quotientRank p U := by
      rw [← card_reduction p B]
      simpa only [B, bot_sup_eq] using he
    exact ⟨hv, (Nat.pow_right_injective hp.out.one_lt heq).trans_lt ht⟩
  refine ⟨⟨fun ⟨hf, ht⟩ => h hf ht, ?_⟩, ?_⟩
  · rintro ⟨hf, ht⟩
    have hu : U = V := norm_image_of_rank p n M ht
    rw [hu]
    have : Finite (M ⧸ (B ⊔ V)) := by simpa [B] using hf
    exact ⟨hf, lt_of_le_of_lt (quotientRank_mono p
      (sup_le_sup (show B ≤ V from bot_le) le_rfl)) ht⟩
  · intro hf ht
    obtain ⟨hv, hd⟩ := h hf ht
    exact norm_image_of_rank p n M hd

end B0193
