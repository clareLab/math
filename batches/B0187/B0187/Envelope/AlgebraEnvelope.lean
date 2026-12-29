module

public import B0187.Envelope.AlgebraProperties
public import B0187.Envelope.Coefficients
public import B0187.Envelope.Corners

@[expose] public section

namespace B0187

noncomputable section

open Statements

theorem algebraEnvelope : AlgebraEnvelope := by
  intro k _ A _ _ hA
  obtain ⟨β, hz, hs, hc, hg⟩ := exists_spanning_coefficients hA
  have hf := envelopeAlgHom_injective k β hs
  have hinf : Nontrivial A → Infinite (envelopeSubalgebra k β) := by
    intro h
    have := infinite_envelopeSubring β
    have hle : envelopeSubring β ≤ (envelopeSubalgebra k β).toSubring :=
      Subring.closure_le.mpr fun _ hx => Algebra.subset_adjoin hx
    exact Infinite.of_injective (fun x : envelopeSubring β =>
      (⟨x.val, hle x.property⟩ : envelopeSubalgebra k β))
      (fun _ _ he => Subtype.ext (congrArg (fun z : envelopeSubalgebra k β => z.val) he))
  exact ⟨envelopeSubalgebra k β, inferInstance, inferInstance, envelopeAlgHom k β hs, hf,
    hinf, isGeneratedAsAlgebra_envelopeSubalgebra k β hz,
    fun h => isGeneratedAsRing_envelopeSubalgebra k β hz (hc h),
    isRankHomeomorphism_envelopeAlgHom k β hs,
    fun r hr => ⟨isFaithful_iff_envelopeAlgHom k β hs r hr,
      isAlgebraRealizable_iff_envelopeAlgHom k β hs r hr⟩,
    isDyadicMatrixCompletion_envelopeAlgHom k β hs, hasSameCentre_envelopeAlgHom k β hs,
    idealContraction_subring β (envelopeSubalgebra k β).toSubring
      (fun _ hx => Algebra.subset_adjoin hx) (scalar_mem_envelopeSubalgebra k β hs)
      (envelopeSubalgebra_le_locallyConstant k β),
    isSimpleRing_envelopeSubalgebra_iff k β hs, isLinearSoficAlgebra_envelope_iff k β hs,
    hasLocallySubexponentialGrowth_of_injective (envelopeAlgHom k β hs) hf, hg⟩

end

end B0187
