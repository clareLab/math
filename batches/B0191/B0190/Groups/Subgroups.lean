module

public import B0190.Groups.SoficCombination

public section

namespace B0190

open B0062.Statements (IsSofic IsLinearSofic)

theorem isSofic_of_injective {H G : Type*} [Group H] [Group G] (f : H →* G)
    (hf : Function.Injective f) (hG : IsSofic G) : IsSofic H := by
  classical
  intro F ε hε
  obtain ⟨m, σ, hm, h1, hmul, hfix⟩ := hG (F.image f) ε hε
  refine ⟨m, fun x => σ (f x), hm, ?_, fun g hg h hh => ?_, fun g hg hg1 => ?_⟩
  · show σ (f 1) = 1
    rw [map_one, h1]
  · have := hmul (f g) (Finset.mem_image_of_mem f hg) (f h) (Finset.mem_image_of_mem f hh)
    rwa [← map_mul] at this
  · refine hfix (f g) (Finset.mem_image_of_mem f hg) fun h => hg1 (hf ?_)
    rw [h, map_one]

theorem isLinearSofic_of_injective {k G G' : Type*} [Field k] [Group G] [Group G']
    (ι : G →* G') (hι : Function.Injective ι) (h : IsLinearSofic k G') : IsLinearSofic k G := by
  classical
  obtain ⟨c, hc, hmod⟩ := h
  have hne : ∀ g : G, g ≠ 1 → ι g ≠ 1 := fun g hg h1 => hg (hι (by rw [h1, map_one]))
  refine ⟨c ∘ ι, fun g hg => hc _ (hne g hg), fun F ε hε => ?_⟩
  obtain ⟨n, θ, hn, h1, hmul, hsep⟩ := hmod (F.image ι) ε hε
  refine ⟨n, θ ∘ ι, hn, by simp [h1], fun g hg h hh => ?_, fun g hg hg1 => ?_⟩
  · have := hmul (ι g) (Finset.mem_image_of_mem ι hg) (ι h) (Finset.mem_image_of_mem ι hh)
    simpa [map_mul] using this
  · exact hsep (ι g) (Finset.mem_image_of_mem ι hg) (hne g hg1)

end B0190
