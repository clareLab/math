module

public import B0198.Cohomology.FixedCoordinates

public section

namespace B0198.Cohomology

open IntermediateField

variable {K L : Type} [Field K] [Field L] [Algebra K L] [Normal K L]
  {J : Subgroup Gal(L/K)} {u : L}

omit [Normal K L] in
theorem generator_index (h2 : (2 : L) ≠ 0) (hu : IsQuadraticGenerator J ⊤ u)
    (τ : Gal(L/K)) (ht : τ ∉ J) : J.index = 2 := by
  apply Subgroup.index_eq_two_iff_exists_notMem_and.mpr
  refine ⟨τ, ht, fun g => ?_⟩
  by_cases hg : g ∈ J
  · exact Or.inr hg
  left
  by_contra hn
  have e := hu.2.2 (g * τ) trivial hn
  rw [AlgEquiv.mul_apply, hu.2.2 τ trivial ht, map_neg, hu.2.2 g trivial hg, neg_neg] at e
  apply mul_ne_zero h2 hu.1
  rw [two_mul]
  exact eq_neg_iff_add_eq_zero.mp e

theorem factor_norm_iff (h2 : (2 : L) ≠ 0) (ho : IsOpen (J : Set Gal(L/K)))
    (hu : IsQuadraticGenerator J ⊤ u) {x : (unitsModule K L).A}
    (hx : (unitsModule K L).Invariants ⊤ x) :
    IsBoundary ((unitsModule K L).factorSet J x) ↔
      NormForm (⊤ : Subgroup Gal(L/K)) (u ^ 2) (unitValue (K := K) (L := L) x) := by
  refine ⟨fun h => norm_of_factor_boundary h2 ho hu hx h (generator_index h2 hu), ?_⟩
  intro h
  by_cases all : ∀ τ, τ ∈ J
  · have e : (unitsModule K L).factorSet J x = 0 := by
      funext g l
      unfold DiscreteModule.factorSet
      split
      · rfl
      · rename_i hn
        exact (hn (Or.inl (all g))).elim
    rw [e]
    exact boundary_zero
  obtain ⟨τ, ht⟩ := not_forall.mp all
  have hi := generator_index h2 hu τ ht
  have hr : J.relIndex ⊤ = 2 := by rw [Subgroup.relIndex_top_right, hi]
  obtain ⟨z, hz, ez⟩ :=
    (binaryNormForm K L h2 J ⊤ le_top hr u hu τ trivial ht _ x.toMul.ne_zero).mpr h
  have nz : z ≠ 0 := fun e => x.toMul.ne_zero (ez.trans (by rw [e, zero_mul]))
  apply (quadraticNorm K L J ho hi τ ht x hx).2.mpr
  exact ⟨_, fixed_unit z nz hz, congrArg Additive.ofMul (Units.ext ez)⟩

end B0198.Cohomology
