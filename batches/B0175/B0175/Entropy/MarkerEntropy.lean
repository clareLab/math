module

public import B0175.Entropy.MarkerMeasureEntropy
public import B0175.Entropy.MarkerTopologicalEntropy

@[expose] public section

namespace B0175

open MeasureTheory Filter Topology

variable {p : ℕ} [Fact p.Prime] {Γ : Type*} [Group Γ] [Countable Γ] {M : Subgroup Γ}
  (ψ : M →* Multiplicative ℤ) {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {d : ℕ}
  {L : Λ → MarkerClass p → Subgroup Γ} {Y : ∀ i κ, AddSubgroup (L i κ → Fin d → ZMod p)}
  (hL : ∀ i κ, L i κ ≤ M) (hψ : ∀ i κ (m : M), (m : Γ) ∈ L i κ → ψ m = 1)
  (hYc : ∀ i κ, IsClosed (Y i κ : Set (L i κ → Fin d → ZMod p)))
  (hY : ∀ i κ, ∀ l₀ : L i κ, ∀ y ∈ Y i κ, (fun l => y (l₀ * l)) ∈ Y i κ)

include hL hψ hY in
theorem soficEntropy_markerSystem_eq {W₀ : ∀ i κ, Finset (L i κ)}
    {P : ∀ i κ, AddSubgroup (W₀ i κ → Fin d → ZMod p)}
    (hYZ : ∀ i κ, (Y i κ : Set (L i κ → Fin d → ZMod p)) ⊆
      finiteTypeSubshift (L i κ) (W₀ i κ) (P i κ))
    {σ c₀ : M} (hσ : ψ σ = Multiplicative.ofAdd 1) (hc₀ : ψ c₀ = 1)
    (c : ℕ → Subgroup Γ) [∀ j, (c j).Normal] [∀ j, (c j).FiniteIndex]
    (hord : Tendsto (fun j => ((c j).subgroupOf (Subgroup.zpowers (c₀ : Γ))).index) atTop
      atTop)
    (hψc : ∀ j (m : M), (m : Γ) ∈ c j → psiResidue (p := p) ψ j m = 0)
    [Infinite (Γ ⧸ M)] (hsepM : ∀ g ∉ M, ∀ᶠ j in atTop, g ∉ M ⊔ c j)
    (hsep : ∀ i κ, ∀ g ∉ L i κ, ∀ᶠ j in atTop, g ∉ L i κ ⊔ c j)
    (C : ℕ → ∀ i κ, AddSubgroup (L i κ → Fin d → ZMod p))
    (hCinv : ∀ j i κ, ∀ l₀ : L i κ, ∀ y ∈ C j i κ, (fun l => y (l₀ * l)) ∈ C j i κ)
    (hCper : ∀ j i κ, ∀ y ∈ C j i κ, ∀ m : L i κ, (m : Γ) ∈ c j → ∀ l, y (m * l) = y l)
    (hpat : ∀ i κ (F : Finset (L i κ)), ∀ᶠ j in atTop,
      (fun y : L i κ → Fin d → ZMod p => fun f : F => y f) '' (C j i κ : Set _) =
        (fun y : L i κ → Fin d → ZMod p => fun f : F => y f) '' (Y i κ : Set _))
    (hCfin : ∀ j i κ, Finite (C j i κ)) (γ : Λ → MarkerClass p → ℝ)
    (hlow : ∀ i κ, Tendsto (fun j => Real.log (Nat.card (C j i κ)) /
      ((c j).subgroupOf (L i κ)).index) atTop (𝓝 (γ i κ)))
    (hup : ∀ i κ, Tendsto (fun j => Real.log (Nat.card (periodicPoints (L i κ) (c j)
      (finiteTypeSubshift (L i κ) (W₀ i κ) (P i κ)))) / ((c j).subgroupOf (L i κ)).index)
        atTop (𝓝 (γ i κ)))
    (s : ℝ) (hs : Tendsto (fun J => ∑ i, ∑ κ ∈ classesBelow (p := p) J,
      γ i κ / ((p : ℝ) ^ 2) ^ (κ.1.1 + 1)) atTop (𝓝 s)) :
    soficMeasureEntropy (markerMeasure ψ L Y hYc) c = s ∧
      soficTopologicalEntropy (markerSystem ψ L Y) c = s := by
  obtain ⟨hprob, hX, -⟩ := markerMeasure_spec ψ L Y hL hψ hYc
  have hlow' : (s : EReal) ≤ soficMeasureEntropy (markerMeasure ψ L Y hYc) c :=
    le_of_tendsto ((continuous_coe_real_ereal.tendsto _).comp hs)
      (Eventually.of_forall fun J => le_soficMeasureEntropy_markerMeasure ψ hL hψ hYc hY hσ c
        hψc hsepM hsep C hCinv hCper hpat hCfin γ hlow J)
  have hb1 : (1 : ℝ) < (p : ℝ) ^ 2 := by
    have : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    nlinarith
  have hU : Tendsto (fun J => ∑ i, (∑ κ ∈ classesBelow (p := p) J,
      γ i κ / ((p : ℝ) ^ 2) ^ (κ.1.1 + 1) + Real.log ((p : ℝ) ^ d) / ((p : ℝ) ^ 2) ^ J))
        atTop (𝓝 s) := by
    have hq : Tendsto (fun J : ℕ => (Fintype.card Λ : ℝ) *
        (Real.log ((p : ℝ) ^ d) / ((p : ℝ) ^ 2) ^ J)) atTop (𝓝 ((Fintype.card Λ : ℝ) * 0)) :=
      ((tendsto_const_nhds (x := Real.log ((p : ℝ) ^ d))).div_atTop
        (tendsto_pow_atTop_atTop_of_one_lt hb1)).const_mul _
    have h := hs.add hq
    rw [mul_zero, add_zero] at h
    refine h.congr fun J => ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hup' : soficTopologicalEntropy (markerSystem ψ L Y) c ≤ (s : EReal) :=
    ge_of_tendsto ((continuous_coe_real_ereal.tendsto _).comp hU)
      (Eventually.of_forall fun J => soficTopologicalEntropy_markerSystem_le ψ hL hψ hYZ hσ
        hc₀ c hord γ hup J)
  have hvar := soficMeasureEntropy_le_soficTopologicalEntropy hX
    (c := c) fun j => inferInstance
  exact ⟨le_antisymm (hvar.trans hup') hlow', le_antisymm hup' (hlow'.trans hvar)⟩

end B0175
