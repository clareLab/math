module

public import B0182.Range.CyclicReduction
public import B0182.Reduction.Families
public import B0182.Necessity.Abramov

@[expose] public section

namespace B0182

def AbramovCyclicExtension : Prop :=
  ∀ p r k : ℕ, p.Prime → 2 ≤ r → 2 ≤ k → k ≤ p + 2 →
    ∀ (G : Type) [AddCommGroup G] [Countable G], (∀ g : G, p ^ r • g = 0) →
      ∀ t : G, (∀ x, ∃ n : ℕ, p • (x - n • t) = 0) → HasAbramovProperty G k

theorem abramovBoundedExponent_of_cyclicExtension (h : AbramovCyclicExtension) :
    Statements.AbramovBoundedExponent := by
  intro Γ _ _ ht k hk
  refine ⟨abramovBoundedExponent_necessary Γ ht k hk, ?_⟩
  obtain ⟨m, hm, ht⟩ := ht
  refine hasAbramovProperty_of_prime_powers hk ?_ m hm Γ ht
  intro p r hp hr hkp G _ _ _ hG hfin
  have : NeZero (p ^ r) := ⟨pow_ne_zero _ hp.ne_zero⟩
  exact hasAbramovProperty_of_cyclic_image hG hfin (h p r k hp hr hk hkp)

theorem strongInverseFamilies_of_cyclicExtension (h : AbramovCyclicExtension) :
    Statements.StrongInverseFamilies :=
  strongInverseFamilies_of_abramovBoundedExponent (abramovBoundedExponent_of_cyclicExtension h)

end B0182
