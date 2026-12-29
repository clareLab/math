module

public import B0187.Groups.Quotient
public import B0187.Envelope.CentralEmbedding

@[expose] public section

namespace B0187

noncomputable section

open Statements
open scoped commutatorElement

variable {G A k : Type*} [Group G] [Ring A] [Field k]
  {n : ℕ → ℕ} {ω : Ultrafilter ℕ}

theorem exists_projective_embedding (hn : ∀ i, 0 < n i)
    (f : A →+* RankUltraproduct k n ω) (hf : Function.Injective f)
    (hc : ∀ z ∈ Set.center A, f z ∈ Set.center _) (β : ℕ → A) (hβ : Function.Surjective β)
    (ι : G →* Aˣ) (hi : Function.Injective ι) (h : ∀ g, ∃ a b : Aˣ, ⁅a, b⁆ = ι g)
    (d : G → G → ℝ)
    (hd : ∀ g g', entryRank (quotientRank k n ω) (f (ι g).val - f (ι g').val) = d g g') :
    ∃ (e : ProjectiveElementaryGroup (envelopeSubring β) →
        ProjectiveElementaryGroup (envelopeSubring β) → ℝ)
      (j : G →* ProjectiveElementaryGroup (envelopeSubring β)),
        IsRankMetric k _ e ∧ Function.Injective j ∧
        ∀ g g', 8 / 25 * d g g' ≤ e (j g) (j g') ∧ e (j g) (j g') ≤ 2 / 5 * d g g' := by
  obtain ⟨F, hF, hcen, he⟩ := exists_central_embedding hβ hn f hf hc
  let ψ := Units.map (envelopeRingHom β hβ).toMonoidHom
  have hψ : Function.Injective ψ := fun _ _ heq =>
    Units.ext (envelopeRingHom_injective β hβ (congrArg Units.val heq))
  have hn' (i : ℕ) : 0 < pairedSize n i := Nat.mul_pos (Nat.two_pow_pos _) (hn _)
  refine exists_projective_metric F hn' hF hcen (ψ.comp ι) (hψ.comp hi) ?_ d ?_
  · intro g
    obtain ⟨a, b, hab⟩ := h g
    exact ⟨ψ a, ψ b, (map_commutatorElement ψ a b).symm.trans (congrArg ψ hab)⟩
  · intro g g'
    change entryRank _ (F (envelopeRingHom β hβ (ι g).val) -
      F (envelopeRingHom β hβ (ι g').val)) = _
    rw [← map_sub, ← map_sub, he, map_sub, hd]

theorem exists_surjective_of_countable (A : Type*) [Ring A] (hc : Countable A) :
    ∃ β : ℕ → A, Function.Surjective β ∧ ∀ j < 2, β j = 0 := by
  obtain ⟨s, hs⟩ := exists_surjective_nat A
  refine ⟨fun j => if j < 2 then 0 else s (j - 2), fun x => ?_, fun j hj => ite_eq_left hj⟩
  obtain ⟨j, rfl⟩ := hs x
  exact ⟨j + 2, by simp⟩

theorem simpleKazhdanEnvelope : SimpleKazhdanEnvelope := by
  intro k _ G _ d hc h
  obtain ⟨ω, n, B, ι, hn, hB, hv, hs, _, hz, hi, hd, b, hcom⟩ :=
    exists_regular_subring_embedding hc h
  obtain ⟨β, hβ, h0⟩ := exists_surjective_of_countable B hB
  have hr := isSylvesterRank_comap B.subtype (isSylvesterRank_quotientRank hn)
  have hf := faithful_comap_of_injective (isFaithful_quotientRank hn) B.subtype
    Subtype.val_injective
  have := isSimpleGroup_projectiveEnvelope β hβ hr hf hv
  have hnt : Nontrivial B := @IsSimpleRing.instNontrivial B _ hs
  have := infinite_envelopeSubring β
  obtain ⟨e, j, he, hj, hb⟩ := exists_projective_embedding hn B.subtype
    Subtype.val_injective hz β hβ ι hi (fun g => by
      obtain ⟨a, ha⟩ := hcom g
      exact ⟨a, b, ha⟩) d hd
  exact exists_small_quotient (isGeneratedAsRing_envelopeSubring β h0) d e j he hj hb

end

end B0187
