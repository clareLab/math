module

public import B0193.Algebra.CompactNakayama

public section

namespace B0193

open Submodule

theorem finite_type_of_finite_reduction {R M : Type} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [CompactSpace R] [AddCommGroup M] [Module R M]
    [TopologicalSpace M] [IsTopologicalAddGroup M] [CompactSpace M] [T2Space M]
    [TotallyDisconnectedSpace M] [ContinuousSMul R M] (p : ℕ)
    (hp : (p : R) ∈ Ring.jacobson R) [Finite (M ⧸ multiples p R M)] :
    Module.Finite R M := by
  classical
  let D := multiples p R M
  choose v hv using D.mkQ_surjective
  let s := (Set.finite_range v).toFinset
  have hs : (s : Set M) = Set.range v := Set.Finite.coe_toFinset _
  have hD : D ≤ Ring.jacobson R • (⊤ : Submodule R M) :=
    smul_mono ((Ring.jacobson R).span_singleton_le_iff_mem.mpr hp) le_rfl
  have ht : span R (s : Set M) ⊔ Ring.jacobson R • (⊤ : Submodule R M) = ⊤ := by
    refine eq_top_iff.mpr fun x _ => ?_
    have hx : x - v (D.mkQ x) ∈ D := by
      apply (Submodule.Quotient.mk_eq_zero D).mp
      change D.mkQ (x - v (D.mkQ x)) = 0
      rw [map_sub, hv, sub_self]
    rw [hs]
    exact mem_sup.mpr ⟨_, subset_span (Set.mem_range_self _), _, hD hx, add_sub_cancel _ _⟩
  exact ⟨s, compact_generation R M s ht⟩

end B0193
