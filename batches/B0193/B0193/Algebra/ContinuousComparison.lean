module

public import B0193.Algebra.CokernelRepresentatives
public import B0193.Algebra.ScalarLifting
public import B0193.Algebra.UniformCyclicNorm

public section

namespace B0193

theorem continuous_comparison : Statements.ContinuousComparison := by
  intro p hp R M _ _ _ _ _ _ _ _ _ _ _ _ h hm hf a c
  obtain ⟨b, B, hb⟩ := uniform_cyclic_norm p R M h hm hf a c
  refine ⟨b, B, ?_⟩
  intro m Y _ _ _ _ _ _ f hc hz he hq J hj hr n hn
  obtain ⟨r, hr'⟩ := he
  obtain ⟨q, hq⟩ := hq
  have hs : ∀ t : Series p 1, ∃ s : R, ∀ x, f (s • x) = t • f x := by
    refine scalar_lifting p 1 R M Y f hc fun i => ⟨r - 1, fun x => ?_⟩
    rw [Subsingleton.elim i (0 : Fin 1), sub_smul, one_smul, map_sub, hr',
      add_smul, one_smul, add_sub_cancel_left]
  obtain ⟨h₁, h₂, h₃⟩ := hb m Y f hz hs (cokernel_representatives p a M Y f q hq)
    J hj hr n hn
  refine ⟨h₁, h₂, fun g hg ho hst => h₃ (m - 1) g (by omega) ?_ hst⟩
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ m)]

end B0193
