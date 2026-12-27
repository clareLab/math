module

public import B0158.Statements.Main
public import B0096.ChainDependence

@[expose] public section

namespace B0158

noncomputable section

open Filter Topology B0096 Lueck

theorem tendsto_sub_nullity {p : ℕ} [Fact p.Prime] {r a b : ℕ}
    (M : Matrix (Fin a) (Fin b) (MonoidAlgebra (ZMod p) (FreeGroup (Fin r)))) {V : Type}
    [DecidableEq V] [MulAction (FreeGroup (Fin r)) V] {L : AbstractSimplicialComplex V}
    (hL : IsInvariant (FreeGroup (Fin r)) L) (χ : ℤ)
    (hβ : ∀ (N : Subgroup (FreeGroup (Fin r))) [N.Normal] [N.FiniteIndex],
      quotientBetti (ZMod p) L N 3 = nullity M N ∧
      (quotientBetti (ZMod p) L N 2 : ℤ) = nullity M N + χ * N.index)
    (Γ' : Subgroup (FreeGroup (Fin r))) [Γ'.FiniteIndex]
    (hformula : ∀ c : ℕ → Subgroup (SemidirectGroup hL Γ'), IsResidualChain c →
      ∀ (k : Type) [Field k] (q : ℕ), 3 ≤ q →
        Tendsto (fun j => (groupBetti k (c j) q : ℝ) / (c j).index -
          (quotientBetti k L (((c j).comap SemidirectProduct.inr).map Γ'.subtype) (q - 1) : ℝ) /
            ((c j).comap SemidirectProduct.inr).index) atTop (𝓝 0))
    (Ξ : ℕ → Subgroup (FreeGroup (Fin r))) [∀ j, (Ξ j).Normal]
    (Y : ℕ → Subgroup (SemidirectGroup hL Γ')) (hΞ : IsResidualChain Ξ)
    (hY : IsResidualChain Y) (hle : ∀ j, Ξ j ≤ Γ')
    (hcomap : ∀ j, (Y j).comap SemidirectProduct.inr = (Ξ j).subgroupOf Γ') :
    Tendsto (fun j => (groupBetti (ZMod p) (Y j) 4 : ℝ) / (Y j).index -
        Γ'.index * normalizedNullity M (Ξ j)) atTop (𝓝 0) ∧
      Tendsto (fun j => (groupBetti (ZMod p) (Y j) 3 : ℝ) / (Y j).index -
        Γ'.index * (normalizedNullity M (Ξ j) + χ)) atTop (𝓝 0) := by
  have hmap : ∀ j, ((Y j).comap SemidirectProduct.inr).map Γ'.subtype = Ξ j := fun j => by
    rw [hcomap, Subgroup.subgroupOf_map_subtype, inf_of_le_left (hle j)]
  have hidx : ∀ j, ((Y j).comap SemidirectProduct.inr).index = (Ξ j).relIndex Γ' := fun j => by
    rw [hcomap]; rfl
  have q4 : ∀ j, (quotientBetti (ZMod p) L (((Y j).comap SemidirectProduct.inr).map
      Γ'.subtype) (4 - 1) : ℝ) / ((Y j).comap SemidirectProduct.inr).index =
        Γ'.index * normalizedNullity M (Ξ j) := fun j => by
    have := hΞ.2.1 j
    rw [hmap, hidx, show 4 - 1 = 3 from rfl, (hβ (Ξ j)).1,
      index_mul_normalizedNullity M (hle j)]
  have q3 : ∀ j, (quotientBetti (ZMod p) L (((Y j).comap SemidirectProduct.inr).map
      Γ'.subtype) (3 - 1) : ℝ) / ((Y j).comap SemidirectProduct.inr).index =
        Γ'.index * (normalizedNullity M (Ξ j) + χ) := fun j => by
    have := hΞ.2.1 j
    have h2 : (quotientBetti (ZMod p) L (Ξ j) 2 : ℝ) = nullity M (Ξ j) + χ * (Ξ j).index := by
      exact_mod_cast (hβ (Ξ j)).2
    have hK : (0 : ℝ) < Γ'.index := Nat.cast_pos.2 Subgroup.index_pos
    have hN : (0 : ℝ) < (Ξ j).index := Nat.cast_pos.2 Subgroup.index_pos
    have hrel : ((Ξ j).index : ℝ) = (Ξ j).relIndex Γ' * Γ'.index := by
      rw [← Subgroup.relIndex_mul_index (hle j), Nat.cast_mul]
    have hR : (0 : ℝ) < (Ξ j).relIndex Γ' := by
      rw [hrel] at hN; exact pos_of_mul_pos_left hN hK.le
    rw [hmap, hidx, show 3 - 1 = 2 from rfl, h2, normalizedNullity, hrel]
    field_simp
  refine ⟨(hformula Y hY (ZMod p) 4 (by norm_num)).congr fun j => ?_,
    (hformula Y hY (ZMod p) 3 (by norm_num)).congr fun j => ?_⟩
  · rw [q4]
  · rw [q3]

theorem nullityTransfer :
    ∀ (p : ℕ) [Fact p.Prime] (r a b : ℕ), 0 < r → 0 < b →
      ∀ M : Matrix (Fin a) (Fin b) (MonoidAlgebra (ZMod p) (FreeGroup (Fin r))),
      ∃ (S : Finset (FreeGroup (Fin r))) (χ : ℤ), 1 ∉ S ∧
        ∀ (Γ' : Subgroup (FreeGroup (Fin r))) [Γ'.Normal] [Γ'.FiniteIndex], (∀ s ∈ S, s ∉ Γ') →
          ∃ (X : PrecubicalSet) (v : X.cube 0), X.IsSpecial ∧ X.IsCompact ∧ X.IsConnected ∧
            X.HasDimension 5 ∧ ∃ (G : Type) (_ : Group G) (ι : Γ' →* G),
              Nonempty (G ≃* X.FundamentalGroup v) ∧ Function.Injective ι ∧
              (∀ Λ : ℕ → Subgroup (FreeGroup (Fin r)), IsResidualChain Λ →
                (∀ j, ∃ e, (Λ j).index = p ^ e) →
                ∃ c : ℕ → Subgroup G, IsResidualChain c ∧
                  (∀ j, (c j).comap ι = (Λ j).subgroupOf Γ') ∧ ∀ j, ∃ e, (c j).index = p ^ e) ∧
              ∀ (Λ : ℕ → Subgroup (FreeGroup (Fin r))) [∀ j, (Λ j).Normal]
                (c : ℕ → Subgroup G), IsResidualChain Λ → IsResidualChain c →
                (∀ j, Λ j ≤ Γ') → (∀ j, (c j).comap ι = (Λ j).subgroupOf Γ') →
                Tendsto (fun j => (groupBetti (ZMod p) (c j) 4 : ℝ) / (c j).index -
                  Γ'.index * normalizedNullity M (Λ j)) atTop (𝓝 0) ∧
                Tendsto (fun j => (groupBetti (ZMod p) (c j) 3 : ℝ) / (c j).index -
                  Γ'.index * (normalizedNullity M (Λ j) + χ)) atTop (𝓝 0) := by
  intro p _ r a b hr hb M
  have : Nonempty (Fin b) := ⟨⟨0, hb⟩⟩
  obtain ⟨V, _, _, L, hL, hfree, horb, hloc, hdim, χ, hβ⟩ := exists_realisation (p := p) M
  obtain ⟨S, hS1, hS⟩ := specialRealisation r V L hL hfree horb hloc
  refine ⟨S, χ, hS1, fun Γ' _ _ hΓ' => ?_⟩
  obtain ⟨⟨X, v, -, hcpt, hconn, hdimX, ⟨e⟩, hspec⟩, -, -, hformula⟩ := hS Γ'
  refine ⟨X, v, hspec hΓ', hcpt, hconn, hdimX hr 3 hdim, _, inferInstance,
    SemidirectProduct.inr, ⟨e⟩, SemidirectProduct.inr_injective, ?_, ?_⟩
  · intro Λ hΛ hp
    obtain ⟨c, hc, hcomap, hpc⟩ := exists_residualChain hL Γ' hfree horb hloc Λ hΛ p
    exact ⟨c, hc, hcomap, hpc hp⟩
  · intro Λ _ c hΛ hc hle hcomap
    exact tendsto_sub_nullity M hL χ hβ Γ' hformula Λ c hΛ hc hle hcomap

theorem nullityHomologyGrowth : Statements.NullityHomologyGrowth := by
  intro p _ r a b hb M
  have : Nonempty (Fin b) := ⟨⟨0, hb⟩⟩
  obtain ⟨V, _, _, L, hL, hfree, horb, hloc, hdim, χ, hβ⟩ := exists_realisation (p := p) M
  obtain ⟨S, hS1, hS⟩ := specialRealisation r V L hL hfree horb hloc
  refine ⟨V, inferInstance, inferInstance, L, hL, hfree, horb, hloc, hdim, χ, S, hS1, hβ,
    fun Γ' _ _ => ?_⟩
  obtain ⟨⟨X, v, -, hcpt, hconn, hdimX, ⟨e⟩, hspec⟩, -, -, hformula⟩ := hS Γ'
  exact ⟨fun hΓ' => ⟨X, v, hspec hΓ', hcpt, hconn, fun hr => hdimX hr 3 hdim, ⟨e⟩⟩,
    fun Λ _ c hΛ hc hle hcomap => tendsto_sub_nullity M hL χ hβ Γ' hformula Λ c hΛ hc hle hcomap⟩

end

end B0158
