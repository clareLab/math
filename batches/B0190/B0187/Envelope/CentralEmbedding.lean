module

public import B0187.Envelope.CentralRealization

@[expose] public section

namespace B0187

noncomputable section

open Statements Filter Topology

variable {A k : Type*} [Ring A] [Field k] {β : ℕ → A}
  {n : ℕ → ℕ} {ω : Ultrafilter ℕ}

theorem exists_central_embedding (hβ : Function.Surjective β)
    (hn : ∀ i, 0 < n i) (f : A →+* RankUltraproduct k n ω) (hf : Function.Injective f)
    (hc : ∀ z ∈ Set.center A, f z ∈ Set.center _) :
    ∃ F : envelopeSubring β →+* RankUltraproduct k (pairedSize n) (pairedUltrafilter ω),
      Function.Injective F ∧ (∀ z ∈ Set.center (envelopeSubring β), F z ∈ Set.center _) ∧
      ∀ a, entryRank (quotientRank k (pairedSize n) (pairedUltrafilter ω))
        (F (envelopeRingHom β hβ a)) = entryRank (quotientRank k n ω) (f a) := by
  let S := envelopeSubring β
  have hS : S ≤ Subring.closure (envelopeGenerators β ∪ Set.range (scalar : A → Operator A)) :=
    Subring.closure_mono Set.subset_union_left
  let θ := representative ∘ f
  let ρ := RankFunction.comap f (quotientRank k n ω)
  have hr : IsSylvesterRank ρ := isSylvesterRank_comap f (isSylvesterRank_quotientRank hn)
  have ht : ∀ a b (X : Matrix (Fin a) (Fin b) A),
      Tendsto (fun i => ((expandMatrix θ X i).rank : ℝ) / n i) ω (𝓝 (ρ a b X)) :=
    fun a b X => tendsto_ultraRank (θ := representative) hn (X.map f)
  have ha (a b) : IsNegligible ω (θ (a + b) - θ a - θ b) := by
    unfold θ
    simpa only [Function.comp_apply, map_add] using representative_add (f a) (f b)
  have hm (a b) : IsNegligible ω (θ (a * b) - θ a * θ b) := by
    unfold θ
    simpa only [Function.comp_apply, map_mul] using representative_mul (f a) (f b)
  have h1 : IsNegligible ω (θ 1 - 1) := by
    simp only [θ, Function.comp_apply, map_one]
    exact representative_one
  let T := pairedMap S β hS θ
  let F := modelRingHom (pairedUltrafilter ω) T
    (fun a b => isNegligible_pairedMap_add hr ht ha a b _ rfl)
    (fun a b => isNegligible_pairedMap_mul hr ht ha hm a b _ rfl)
    (isNegligible_pairedMap_one hr ht ha h1 _ rfl)
  let r := quotientRank k (pairedSize n) (pairedUltrafilter ω)
  have hn' (i : ℕ) : 0 < pairedSize n i := Nat.mul_pos (Nat.two_pow_pos _) (hn _)
  have he : RankFunction.comap F r = extendedRank S β hS ρ :=
    comap_eq_of_model hn' T F (fun _ => rfl) (fun _ _ X => tendsto_rank_pairedMap hr ht X)
  have he' : RankFunction.comap (envelopeRingHom β hβ) (RankFunction.comap F r) = ρ := by
    rw [he]
    exact comap_extendedRank S β hS hr (scalar_mem_envelopeSubring β hβ)
  have hsr : IsSylvesterRank r := isSylvesterRank_quotientRank hn'
  refine ⟨F, ?_, ?_, fun a => ?_⟩
  · have hfaith := (isFaithful_iff_envelopeRingHom β hβ _ (isSylvesterRank_comap F hsr)).mpr
      (show (RankFunction.comap (envelopeRingHom β hβ) (RankFunction.comap F r)).IsFaithful by
        rw [he']
        exact fun a h => hf ((isFaithful_quotientRank hn (f a) h).trans (map_zero f).symm))
    exact injective_of_comap_eq hsr hfaith F rfl
  · intro z hz
    obtain ⟨a, ha', rfl⟩ := (hasSameCentre_envelopeRingHom β hβ z).mp hz
    obtain ⟨c, hcc⟩ := (mem_center_rankUltraproduct_iff _).mp (hc _ ha')
    have hne : IsNegligible ω (θ a - scalarSequence n c) := by
      rw [← projection_eq_zero_iff, map_sub, hcc, sub_eq_zero]
      exact projection_representative _
    have hh := isNegligible_pairedMap_scalar (β := β) (hS := hS) hr ht ha
      (envelopeRingHom β hβ a) a rfl c hne
    rw [← projection_eq_zero_iff, map_sub, sub_eq_zero] at hh
    exact (mem_center_rankUltraproduct_iff _).mpr ⟨_, hh.symm⟩
  · exact congrArg (fun s : RankFunction A => entryRank s a) he'

end

end B0187
