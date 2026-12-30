module

public import B0190.Embeddings
public import B0191.Groups.Hyperlinear
public import B0191.Thompson.Soficity

@[expose] public section

namespace B0191

noncomputable section

open Statements
open B0062.Statements (EL IsLinearSofic)

universe u v

theorem isHyperlinear_of_injective {G H : Type*} [Group G] [Group H]
    (f : H →* G) (hf : Function.Injective f) (h : IsHyperlinear G) : IsHyperlinear H := by
  classical
  intro F ε hε
  obtain ⟨n, θ, hn, h1, hm, ht⟩ := h (F.image f) ε hε
  refine ⟨n, θ ∘ f, hn, by simp [h1], fun g hg a ha => ?_, fun g hg hne => ?_⟩
  · simpa only [Function.comp_apply, map_mul] using
      hm (f g) (Finset.mem_image_of_mem _ hg) (f a) (Finset.mem_image_of_mem _ ha)
  · exact ht (f g) (Finset.mem_image_of_mem _ hg) (fun he => hne (hf (he.trans (map_one f).symm)))

theorem exists_nonhyperlinear_of_thompsonObstruction (h : ThompsonObstruction.{v})
    (k : Type v) [Field k] :
    ∃ (H : Type) (_ : Group H), Countable H ∧ IsLinearSofic k H ∧ ¬ IsHyperlinear H := by
  obtain ⟨_, _, hZ, hp⟩ := h
  rcases CharP.exists' k with h0 | ⟨p, hprime, hchar⟩
  · obtain ⟨hc, _, _, _, _, hh, hl⟩ := hZ
    exact ⟨EL 3 (MonoidAlgebra ℤ thompsonV), inferInstance, hc, hl k, hh⟩
  · obtain ⟨hc, _, _, _, _, hh, hl⟩ := hp p hprime.out
    exact ⟨EL 3 (MonoidAlgebra (ZMod p) thompsonV), inferInstance, hc, hl k, hh⟩

end

end B0191
