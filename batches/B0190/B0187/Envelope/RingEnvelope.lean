module

public import B0187.Envelope.Realization
public import B0187.Envelope.Corners
public import B0187.Envelope.Faithful
public import Mathlib.Logic.Encodable.Basic

@[expose] public section

namespace B0187

noncomputable section

open Statements

theorem ringEnvelope : RingEnvelope := by
  intro A _ hA
  obtain ⟨g, hg⟩ := exists_surjective_nat A
  let β : ℕ → A := fun e => if e < 2 then 0 else g (e - 2)
  have hβ : Function.Surjective β := fun a => by
    obtain ⟨e, rfl⟩ := hg a
    refine ⟨e + 2, ?_⟩
    show (if e + 2 < 2 then 0 else g (e + 2 - 2)) = g e
    split_ifs with h
    · exact absurd h (by omega)
    · rw [Nat.add_sub_cancel]
  have hβ0 : ∀ e, e < 2 → β e = 0 := fun e he => by
    show (if e < 2 then 0 else g (e - 2)) = 0
    split_ifs
    rfl
  exact ⟨envelopeSubring β, inferInstance, envelopeRingHom β hβ, envelopeRingHom_injective β hβ,
    fun _ => infinite_envelopeSubring β, isGeneratedAsRing_envelopeSubring β hβ0,
    isRankHomeomorphism_envelopeRingHom β hβ,
    fun r hr => ⟨isFaithful_iff_envelopeRingHom β hβ r hr,
      fun k _ => isMatrixRealizable_iff_envelopeRingHom β hβ k r hr⟩,
    isDyadicMatrixCompletion_envelopeRingHom β hβ, hasSameCentre_envelopeRingHom β hβ,
    idealContraction_subring β (envelopeSubring β) Subring.subset_closure
      (scalar_mem_envelopeSubring β hβ) (envelopeSubring_le_locallyConstant β),
    isSimpleRing_envelopeSubring_iff β hβ⟩

end

end B0187
