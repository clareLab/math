module

public import B0198.Cohomology.FactorBaseChange

public section

namespace B0198.Cohomology

variable {K : Type} [Field K] [CharZero K]
  {J : Subgroup Gal(AlgebraicClosure K/K)} {u : AlgebraicClosure K}
  {x : (absoluteUnits K).A} {a b : K}

theorem DiscreteModule.factor_double (X : DiscreteModule) (H : Subgroup X.G) (z : X.A) :
    X.factorSet H z + X.factorSet H z = X.factorSet H (z + z) := by
  funext g h
  simp only [Pi.add_apply, factorSet]
  split <;> simp

theorem factor_two (ho : IsOpen (J : Set Gal(AlgebraicClosure K/K)))
    (hu : IsQuadraticGenerator J ⊤ u) (hx : (absoluteUnits K).Invariants ⊤ x) :
    let c := (absoluteUnits K).factorSet J x
    IsTwoCocycle c ∧ IsBoundary (c + c) := by
  intro c
  by_cases all : ∀ τ, τ ∈ J
  · have e : c = 0 := by
      funext g l
      unfold c DiscreteModule.factorSet
      split
      · rfl
      · rename_i hn
        exact (hn (Or.inl (all g))).elim
    rw [e, zero_add]
    exact ⟨⟨IsLocallyConstant.zero, by simp⟩, boundary_zero⟩
  obtain ⟨τ, ht⟩ := not_forall.mp all
  have hi := generator_index two_ne_zero hu τ ht
  refine ⟨DiscreteModule.factor_cocycle ho hi hx, ?_⟩
  let t : (absoluteUnits K).G := τ
  have eq : c + c = (absoluteUnits K).factorSet J (x + t • x) := by
    rw [hx t trivial]
    exact DiscreteModule.factor_double _ _ _
  rw [eq]
  exact DiscreteModule.boundary_of_norm (X := absoluteUnits K) (τ := t) ho hi ht
    (fun g _ => hx g trivial)

end B0198.Cohomology
