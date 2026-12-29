module

public import B0187.Rank.UniqueExtension
public import B0187.Envelope.RingEnvelope
public import B0187.Envelope.AlgebraEnvelope
public import B0187.Groups.IsometricEmbedding

@[expose] public section

namespace B0187

noncomputable section

open Statements

universe u v

theorem uniqueRankRing : UniqueRankRing.{u,v} := by
  intro k _ A _ r ha hf h
  obtain ⟨ω, n, f, hn, hinj, he⟩ := exists_ring_embedding hf h
  obtain ⟨B, hc, hB, hv, hs, hu, hfaith, hcmp, _⟩ := exists_unique_rank_subring
    isVonNeumannRegular_rankUltraproduct (isSylvesterRank_quotientRank hn)
    (isFaithful_quotientRank hn) (strictRankComparison_quotientRank hn) f ha
  let i := f.codRestrict B fun a => hB ⟨a, rfl⟩
  have hi : Function.Injective i := fun _ _ heq => hinj (congrArg Subtype.val heq)
  have hreal := isMatrixRealizable_comap B.subtype
    (isMatrixRealizable_of_isAlgebraRealizable
      (isAlgebraRealizable_quotientRank (k := k) (ω := ω) hn))
  obtain ⟨D, rD, j, hj, hinf, hg, hh, hp, hd, hz, _, hsimple⟩ := ringEnvelope.{v,v} B hc
  obtain ⟨t, ht, htj⟩ := unique_extension_of_homeomorphism hu j hh
  have htfaith := (hp t ht.1).1.mpr (by rw [htj]; exact hfaith)
  have htreal := ((hp t ht.1).2 k).mpr (by rw [htj]; exact hreal)
  refine ⟨B, inferInstance, D, rD, i, j, t, hi, hj, hc, hv, hs, ?_, ?_, ?_, ?_,
    hz, hd, countable_of_isGeneratedAsRing hg, hinf (@IsSimpleRing.instNontrivial B _ hs),
    hsimple.mpr hs,
    hg, ht, htfaith, htreal, ?_⟩
  · rw [htj]
    exact hu
  · rw [htj]
    exact hcmp
  · rw [htj]
    exact hfaith
  · rw [htj]
    exact hreal
  · change RankFunction.comap i (RankFunction.comap j t) = r
    rw [htj]
    exact he

theorem uniqueRankAlgebra : UniqueRankAlgebra.{u,v} := by
  intro k _ A _ _ r ha hf h
  obtain ⟨ω, n, f, hn, hinj, he⟩ := exists_algebra_embedding hf h
  obtain ⟨B, hc, hB, hv, hs, hu, hfaith, hcmp, _⟩ := exists_unique_rank_subring
    isVonNeumannRegular_rankUltraproduct (isSylvesterRank_quotientRank hn)
    (isFaithful_quotientRank hn) (strictRankComparison_quotientRank hn) f.toRingHom ha
  let : Algebra k B := algebraOfRange f B hB
  let i : A →ₐ[k] B := { f.toRingHom.codRestrict B (fun a => hB ⟨a, rfl⟩) with
    commutes' := fun c => Subtype.ext (f.commutes c) }
  let g : B →ₐ[k] RankUltraproduct k n ω := { B.subtype with commutes' := fun _ => rfl }
  have hi : Function.Injective i := fun _ _ heq => hinj (congrArg Subtype.val heq)
  have hreal := isAlgebraRealizable_comap g (isAlgebraRealizable_quotientRank hn)
  obtain ⟨D, rD, aD, j, hj, hinf, _, hg, hh, hp, hd, hz, _, hsimple, _, _⟩ :=
    algebraEnvelope k B (exists_countable_dimension k hc)
  obtain ⟨t, ht, htj⟩ := unique_extension_of_homeomorphism hu (j : B →+* D) hh
  have htfaith := (hp t ht.1).1.mpr (by rw [htj]; exact hfaith)
  have htreal := (hp t ht.1).2.mpr (by rw [htj]; exact hreal)
  refine ⟨B, inferInstance, inferInstance, D, rD, aD, i, j, t, hi, hj, hc, hv, hs, ?_, ?_,
    ?_, ?_, hz, hd, countable_of_isGeneratedAsRing (hg hc),
    hinf (@IsSimpleRing.instNontrivial B _ hs),
    hsimple.mpr hs, hg hc, ht, htfaith, htreal, ?_⟩
  · rw [htj]
    exact hu
  · rw [htj]
    exact hcmp
  · rw [htj]
    exact hfaith
  · rw [htj]
    exact hreal
  · change RankFunction.comap i.toRingHom (RankFunction.comap (j : B →+* D) t) = r
    rw [htj]
    exact he

end

end B0187
