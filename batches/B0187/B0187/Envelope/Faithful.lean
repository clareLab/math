module

public import B0187.Envelope.DyadicCompletion
public import B0187.Rank.Entry

@[expose] public section

namespace B0187

noncomputable section

open Statements

universe u v

variable {A : Type u} [Ring A]

theorem isFaithful_iff_subring (S : Subring (Operator A)) (h₁ : translation 1 ∈ S)
    (h₂ : translation (-1) ∈ S) (hE : parityProjection ∈ S) (hsc : ∀ a, scalar a ∈ S)
    (hLC : S ≤ locallyConstantSubring) (r : RankFunction S) (hr : IsSylvesterRank r) :
    r.IsFaithful ↔
      (RankFunction.comap ((scalar : A →+* Operator A).codRestrict S hsc) r).IsFaithful := by
  have hm : ∀ a : A, (Matrix.of fun _ _ => a : Matrix (Fin 1) (Fin 1) A).map
      ((scalar : A →+* Operator A).codRestrict S hsc) =
        Matrix.of fun _ _ => (scalar : A →+* Operator A).codRestrict S hsc a := fun a => by
    ext
    simp
  constructor
  · intro hf a ha
    rw [RankFunction.comap, hm] at ha
    have h0 := hf _ ha
    exact scalar_injective (by simpa using congrArg Subtype.val h0)
  · intro hf F hF
    by_contra hF0
    have hF0' : (F : Operator A) ≠ 0 := fun h => hF0 (Subtype.ext h)
    obtain ⟨c, hc, n, L, R, hL, hR, hsum⟩ := exists_scalar_eq_sum S h₁ h₂ hE hLC F.2 hF0'
    apply hc
    apply hf c
    have heq : (scalar : A →+* Operator A).codRestrict S hsc c =
        ∑ t ∈ Finset.range n, (⟨L t, hL t⟩ : S) * F * ⟨R t, hR t⟩ := by
      apply Subtype.ext
      simp [hsum]
    have hle : entryRank r ((scalar : A →+* Operator A).codRestrict S hsc c) ≤ 0 := by
      rw [heq]
      refine (hr.entryRank_sum_le _ _).trans ?_
      refine Finset.sum_nonpos fun t _ => ?_
      refine (hr.entryRank_mul_le_left _ _).trans ?_
      refine (hr.entryRank_mul_le_right _ _).trans ?_
      exact le_of_eq hF
    have := le_antisymm hle (hr.entryRank_nonneg _)
    rw [RankFunction.comap, hm]
    exact this

theorem isFaithful_iff_envelopeRingHom (β : ℕ → A) (hβ : Function.Surjective β)
    (r : RankFunction (envelopeSubring β)) (hr : IsSylvesterRank r) :
    r.IsFaithful ↔ (RankFunction.comap (envelopeRingHom β hβ) r).IsFaithful := by
  obtain ⟨h₁, h₂, hE⟩ := generators_mem_closure β
  exact isFaithful_iff_subring _ h₁ h₂ hE (scalar_mem_envelopeSubring β hβ)
    (envelopeSubring_le_locallyConstant β) r hr

theorem isFaithful_iff_envelopeAlgHom (k : Type v) [CommRing k] [Algebra k A] (β : ℕ → A)
    (hβ : Submodule.span k (Set.range β) = ⊤) (r : RankFunction (envelopeSubalgebra k β))
    (hr : IsSylvesterRank r) :
    r.IsFaithful ↔ (RankFunction.comap ((envelopeAlgHom k β hβ : A →ₐ[k] envelopeSubalgebra k β) :
      A →+* envelopeSubalgebra k β) r).IsFaithful := by
  have hgen : envelopeGenerators β ⊆ (envelopeSubalgebra k β).toSubring :=
    fun _ hx => Algebra.subset_adjoin hx
  exact isFaithful_iff_subring (envelopeSubalgebra k β).toSubring
    (hgen (by simp [envelopeGenerators])) (hgen (by simp [envelopeGenerators]))
    (hgen (by simp [envelopeGenerators])) (scalar_mem_envelopeSubalgebra k β hβ)
    (envelopeSubalgebra_le_locallyConstant k β) r hr

end

end B0187
