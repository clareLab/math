module

public import B0183.ProP.MagnusApproximation
public import B0183.ProP.LocalApproximation

@[expose] public section

open B0176 B0176.Series

namespace B0183

open IsLocalRing Series

universe u v w

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] {p : ℕ} [Fact p.Prime] {X : Type w}
  (hG : IsProPGroup p G) (b : FreeProPBasis p G X)

include hG b in
theorem FreeProPBasis.countable_of_chain (ch : SeparatingChain G) : Countable X := by
  classical
  let k := ZMod p
  have hp : (p : k) ∈ (⊥ : Ideal k) := Ideal.mem_bot.mpr (CharP.cast_eq_zero k p)
  have hn : ∀ x, b.generators x ≠ 1 := by
    intro x h
    have he := magnusExpansion_generator ⊥ hp hG b x
    have h1 : groupElement k (1 : G) = 1 := by
      refine Subtype.ext (funext fun U => ?_)
      change MonoidAlgebra.single (QuotientGroup.mk' U.toSubgroup 1) (1 : k) = 1
      rw [map_one, ← MonoidAlgebra.one_def]
    rw [h, h1, map_one] at he
    have hh := congrArg (fun f : Series k X => f.coeff [x]) he
    simp [coeff_add, letter] at hh
  have he : Set.univ ⊆ ⋃ n, {x | b.generators x ∉ ch.subgroup n} := by
    intro x _
    by_contra h
    apply hn x
    apply ch.separates
    simpa using h
  exact (Set.countable_univ_iff.mp
    ((Set.countable_iUnion fun n => (b.converges (ch.subgroup n)).countable).mono he))

include hG b in
theorem free_integral_approximation [Countable X] (k : Type u) [Field k] [CharP k p] :
    HasIntegralApproximation G k := by
  have : IsAdicComplete (maximalIdeal k) k := by rw [maximalIdeal_eq_bot]; infer_instance
  have : CharP (ResidueField k) p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr (by
    rw [← map_natCast (residue k), CharP.cast_eq_zero k p, map_zero])
  intro a c A
  exact fun ch =>
    Filter.Tendsto.comp ((principalFreeApproximation p k G hG X b).1 A).1 ch.tendsto_atBot

theorem noetherianFreeApproximation : Statements.NoetherianFreeApproximation := by
  intro p _ R _ _ _ _ _ G _ _ _ _ _ hG X b a c A
  by_cases hc : Nonempty (SeparatingChain G)
  · have : Countable X := b.countable_of_chain hG hc.some
    exact rankLimit_of_residual_approximation hG (natCast_mem_maximalIdeal p)
      (free_integral_approximation hG b) A
  · exact ⟨innerRank A, fun ch => (hc ⟨ch⟩).elim, normalizedRank_le_innerRank A⟩

end B0183
