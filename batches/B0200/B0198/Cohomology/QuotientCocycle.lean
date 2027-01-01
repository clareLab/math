module

public import B0198.Cohomology.KernelInvariance

public section

namespace B0198.Cohomology

theorem locallyConstant_of_compact_surjection {X Y A : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [CompactSpace X] [T2Space Y] {p : X → Y}
    (hp : Continuous p) (hs : Function.Surjective p) {f : Y → A}
    (hf : IsLocallyConstant (f ∘ p)) : IsLocallyConstant f := by
  intro s
  exact (hp.isClosedMap.isQuotientMap hp hs).isCoinducing.isOpen_preimage.mp (hf s)

variable {G Q A : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
  [Group Q] [TopologicalSpace Q] [T2Space Q] [AddCommGroup A]
  [DistribMulAction G A] [DistribMulAction Q A] {π : G →* Q}

theorem descend_cocycle (hp : Continuous π) (hs : Function.Surjective π)
    (act : ∀ (g : G) (a : A), g • a = π g • a) {c : G → G → A} (hc : IsTwoCocycle c)
    (he : ∀ {g h i j : G}, π g = π i → π h = π j → c g h = c i j) :
    ∃ d : Q → Q → A, IsTwoCocycle d ∧ ∀ g h, d (π g) (π h) = c g h := by
  choose s h using (show Function.Surjective π from hs)
  let d (g i : Q) := c (s g) (s i)
  have e (g i : G) : d (π g) (π i) = c g i := he (h _) (h _)
  refine ⟨d, ⟨?_, ?_⟩, e⟩
  · apply locallyConstant_of_compact_surjection (hp.prodMap hp) (hs.prodMap hs)
    have eq : Function.uncurry d ∘ Prod.map π π = Function.uncurry c := by
      funext p
      exact e _ _
    rw [eq]
    exact hc.1
  · intro a b v
    obtain ⟨x, rfl⟩ := hs a
    obtain ⟨y, rfl⟩ := hs b
    obtain ⟨z, rfl⟩ := hs v
    rw [← map_mul, ← map_mul, e, e, e, e, ← act]
    exact hc.2 _ _ _

end B0198.Cohomology
