module

public import B0096.Construction.Special
public import B0096.Construction.FundamentalGroup
public import B0096.Construction.Chains
public import B0096.Construction.Limit

@[expose] public section

namespace B0096

noncomputable section

open Filter Topology in
def SpecialRealisation : Prop :=
  ∀ (r : ℕ) (V : Type) [DecidableEq V] [MulAction (FreeGroup (Fin r)) V]
    (L : AbstractSimplicialComplex V) (hL : IsInvariant (FreeGroup (Fin r)) L),
    (∀ (g : FreeGroup (Fin r)) (v : V), g • v = v → g = 1) →
    Finite (MulAction.orbitRel.Quotient (FreeGroup (Fin r)) V) →
    (∀ v : V, {s | s ∈ L.faces ∧ v ∈ s}.Finite) →
    ∃ S : Finset (FreeGroup (Fin r)), 1 ∉ S ∧
      ∀ (Γ' : Subgroup (FreeGroup (Fin r))) [Γ'.Normal] [Γ'.FiniteIndex],
        (∃ (X : PrecubicalSet) (v : X.cube 0), X.IsNonpositivelyCurved ∧ X.IsCompact ∧
          X.IsConnected ∧
          (0 < r → ∀ d : ℕ, IsGreatest (Finset.card '' L.faces) (d + 1) →
            X.HasDimension (d + 2)) ∧
          Nonempty ((RightAngledArtinGroup (subdivisionGraph L) ⋊[(artinAction L hL).comp
            Γ'.subtype] Γ') ≃* X.FundamentalGroup v) ∧
          ((∀ s ∈ S, s ∉ Γ') → X.IsSpecial)) ∧
        (∀ Λ : ℕ → Subgroup (FreeGroup (Fin r)), IsResidualChain Λ → (∀ j, Λ j ≤ Γ') →
          ∃ c : ℕ → Subgroup (RightAngledArtinGroup (subdivisionGraph L) ⋊[(artinAction L
            hL).comp Γ'.subtype] Γ'), IsResidualChain c ∧
            ∀ j, (c j).comap SemidirectProduct.inr = (Λ j).subgroupOf Γ') ∧
        (∀ p : ℕ, p.Prime → ∀ Λ : ℕ → Subgroup (FreeGroup (Fin r)), IsResidualChain Λ →
          (∀ j, Λ j ≤ Γ') → (∀ j, ∃ e, (Λ j).index = p ^ e) →
          ∃ c : ℕ → Subgroup (RightAngledArtinGroup (subdivisionGraph L) ⋊[(artinAction L
            hL).comp Γ'.subtype] Γ'), IsResidualChain c ∧
            (∀ j, (c j).comap SemidirectProduct.inr = (Λ j).subgroupOf Γ') ∧
            ∀ j, ∃ e, (c j).index = p ^ e) ∧
        ∀ c : ℕ → Subgroup (RightAngledArtinGroup (subdivisionGraph L) ⋊[(artinAction L
          hL).comp Γ'.subtype] Γ'), IsResidualChain c → ∀ (k : Type) [Field k] (q : ℕ), 3 ≤ q →
          Tendsto (fun j => (groupBetti k (c j) q : ℝ) / (c j).index -
            (quotientBetti k L (((c j).comap SemidirectProduct.inr).map Γ'.subtype) (q - 1) : ℝ) /
              ((c j).comap SemidirectProduct.inr).index) atTop (𝓝 0)

theorem specialRealisation : SpecialRealisation := by
  intro r V _ _ L hL hfree horb hloc
  obtain ⟨R₀, hR₀⟩ := exists_edgeLength_bound L hL hfree horb hloc
  let S : Finset (FreeGroup (Fin r)) :=
    ((wordBall_finite (1 : FreeGroup (Fin r)) (2 * (R₀ + 1) + R₀)).toFinset).erase 1
  refine ⟨S, Finset.notMem_erase 1 _, fun Γ' _ _ => ⟨?_, ?_, ?_, ?_⟩⟩
  · let v := (quotientComplexMap hL Γ' (R₀ + 1) hfree).app 0 (cubeVertex (R₀ + 1) (1, 1))
    refine ⟨quotientComplex hL Γ' (R₀ + 1) hfree, v,
      isNonpositivelyCurved_quotientComplex hL Γ' (R₀ + 1) hfree,
      isCompact_quotientComplex hL Γ' (R₀ + 1) hfree horb hloc,
      isConnected_quotientComplex (R := R₀ + 1) hL Γ' hfree hR₀ (Nat.le_succ R₀),
      fun hr d hd => hasDimension_quotientComplex hL Γ' (R₀ + 1) hfree hr (Nat.le_add_left 1 R₀) hd,
      nonempty_mulEquiv_fundamentalGroup_quotientComplex (R := R₀ + 1) hL Γ' hfree hR₀
        (Nat.le_succ R₀) v, fun hS => isSpecial_quotientComplex hL Γ' (R₀ + 1) hfree hR₀ ?_⟩
    intro γ hγ t ht
    by_contra hne
    have hu : t⁻¹ * (γ * t) ∈ Γ' := by
      simpa [mul_assoc] using (inferInstance : Γ'.Normal).conj_mem _ hγ t⁻¹
    have hu1 : t⁻¹ * (γ * t) ≠ 1 := fun h => hne (by
      rw [inv_mul_eq_one, eq_comm, mul_eq_right] at h
      exact h)
    refine hS _ (Finset.mem_erase.2 ⟨hu1, (Set.Finite.mem_toFinset _).2 ?_⟩) hu
    rw [mem_wordBall, inv_one, one_mul]
    exact ht
  · intro Λ hΛ _
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨c, hc, hcomap, -⟩ := exists_residualChain hL Γ' hfree horb hloc Λ hΛ 2
    exact ⟨c, hc, hcomap⟩
  · intro p hp Λ hΛ _ hpow
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨c, hc, hcomap, hpc⟩ := exists_residualChain hL Γ' hfree horb hloc Λ hΛ p
    exact ⟨c, hc, hcomap, hpc hpow⟩
  · intro c hc k _ q hq
    have : Fact (∀ (g : FreeGroup (Fin r)) (v : V), g • v = v → g = 1) := ⟨hfree⟩
    have : Fact (IsInvariant (FreeGroup (Fin r)) L) := ⟨hL⟩
    exact tendsto_groupBetti_sub hL k (R₀ + 1) hR₀ (Nat.le_succ R₀) horb hloc c hc q hq

end

end B0096
