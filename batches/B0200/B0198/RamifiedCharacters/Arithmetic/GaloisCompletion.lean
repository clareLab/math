module

public import B0198.RamifiedCharacters.Arithmetic.IntermediateCharacters
public import B0198.RamifiedCharacters.Descent.ConjugateExtension

public section

namespace B0198.RamifiedCharacters

theorem finite_transversal {G : Type} [Group G] (H : Subgroup G) [Finite (G ⧸ H)] :
    ∃ R : Finset G, R.card ≤ H.index ∧ ∀ g, ∃ r ∈ R, ∃ k : H, g = r * k.val := by
  classical
  let r : (G ⧸ H) → G := Quotient.out
  let := Fintype.ofFinite (G ⧸ H)
  refine ⟨Finset.univ.image r, ?_, ?_⟩
  · rw [H.index_eq_card, Nat.card_eq_fintype_card, ← Finset.card_univ]
    exact Finset.card_image_le
  intro g
  let x : G ⧸ H := QuotientGroup.mk g
  have he : (QuotientGroup.mk (r x) : G ⧸ H) = QuotientGroup.mk g := Quotient.out_eq x
  exact ⟨r x, Finset.mem_image_of_mem _ (Finset.mem_univ _),
    ⟨(r x)⁻¹ * g, QuotientGroup.eq.mp he⟩, (mul_inv_cancel_left _ _).symm⟩

theorem galois_completion : Statements.GaloisCompletion := by
  intro F E _ _ _ _ _ _ _ _ K A w S T sub over above kill B _ j _ _ _ ρ fixed
  obtain ⟨fin, bound⟩ := intermediate_character_bound F E K A w S T sub over above
  obtain ⟨R, card, reps⟩ := finite_transversal K.fixingSubgroup
  obtain ⟨D, hd, sep⟩ := conjugate_extension j ρ (chosenInertia A w) K.fixingSubgroup
    R kill fixed reps fin
  rw [← K.finrank_eq_fixingSubgroup_index] at card
  exact ⟨D, hd.trans (Nat.pow_le_pow_left (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide) card) bound) _), sep⟩

end B0198.RamifiedCharacters
