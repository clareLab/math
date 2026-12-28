module

public import B0175.Entropy.MarkerUpperBound

@[expose] public section

namespace B0175

open Real Filter Topology

variable {p : ℕ} [Fact p.Prime] {Γ : Type*} [Group Γ] {M : Subgroup Γ}
  (ψ : M →* Multiplicative ℤ) {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {d : ℕ}
  {L : Λ → MarkerClass p → Subgroup Γ} {Y : ∀ i κ, AddSubgroup (L i κ → Fin d → ZMod p)}
  {W₀ : ∀ i κ, Finset (L i κ)} {P : ∀ i κ, AddSubgroup (W₀ i κ → Fin d → ZMod p)}

omit [Fact p.Prime] [DecidableEq Λ] in
theorem markerUpperExponent_div (J : ℕ) {n : ℝ} (hn : n ≠ 0) (T δ : ℝ)
    (q K : Λ → MarkerClass p → ℝ) :
    markerUpperExponent (Λ := Λ) (p := p) (d := d) J n T δ q K / n =
      binEntropy δ + (T / n + δ) * Real.log ((p : ℝ) ^ 2) +
        ∑ i, (∑ κ ∈ classesBelow (p := p) J, (binEntropy δ + δ * Real.log (q i κ) +
          (1 + ((p : ℝ) ^ 2) ^ J * (((p : ℝ) ^ 2) ^ J + 2) * δ) / ((p : ℝ) ^ 2) ^ (κ.1.1 + 1) *
            (Real.log (K i κ) / n)) +
          (1 + ((p : ℝ) ^ 2) ^ J * (((p : ℝ) ^ 2) ^ J + 2) * δ) / ((p : ℝ) ^ 2) ^ J *
            Real.log ((p : ℝ) ^ d)) := by
  unfold markerUpperExponent
  rw [add_div, add_div, Finset.sum_div]
  congr 1
  · congr 1
    · field_simp
    · field_simp
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [add_div, Finset.sum_div]
    congr 1
    · refine Finset.sum_congr rfl fun κ _ => ?_
      field_simp
    · field_simp

theorem tendsto_card_orbitRepresentatives_div {c : ℕ → Subgroup Γ} [∀ j, (c j).Normal]
    [∀ j, (c j).FiniteIndex] (c₀ : Γ)
    (hord : Tendsto (fun j => ((c j).subgroupOf (Subgroup.zpowers c₀)).index) atTop atTop) :
    Tendsto (fun j => ((orbitRepresentatives (N := c j) c₀).card : ℝ) / (c j).index) atTop
      (𝓝 0) := by
  have h1 : Tendsto (fun j => (1 : ℝ) / ((c j).subgroupOf (Subgroup.zpowers c₀)).index) atTop
      (𝓝 0) := tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hord)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
    (fun j => by positivity) fun j => ?_
  have h := card_orbitRepresentatives_mul_le (N := c j) c₀
  have hn : (0 : ℝ) < (c j).index :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero)
  have hi : (0 : ℝ) < ((c j).subgroupOf (Subgroup.zpowers c₀)).index :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero)
  rw [div_le_div_iff₀ hn hi, one_mul]
  exact_mod_cast h

theorem soficTopologicalEntropy_markerSystem_le (hL : ∀ i κ, L i κ ≤ M)
    (hψ : ∀ i κ (m : M), (m : Γ) ∈ L i κ → ψ m = 1)
    (hYZ : ∀ i κ, (Y i κ : Set (L i κ → Fin d → ZMod p)) ⊆
      finiteTypeSubshift (L i κ) (W₀ i κ) (P i κ))
    {σ c₀ : M} (hσ : ψ σ = Multiplicative.ofAdd 1) (hc₀ : ψ c₀ = 1)
    (c : ℕ → Subgroup Γ) [∀ j, (c j).Normal] [∀ j, (c j).FiniteIndex]
    (hord : Tendsto (fun j => ((c j).subgroupOf (Subgroup.zpowers (c₀ : Γ))).index) atTop
      atTop)
    (γ : Λ → MarkerClass p → ℝ)
    (hup : ∀ i κ, Tendsto (fun j => Real.log (Nat.card (periodicPoints (L i κ) (c j)
      (finiteTypeSubshift (L i κ) (W₀ i κ) (P i κ)))) / ((c j).subgroupOf (L i κ)).index)
        atTop (𝓝 (γ i κ)))
    (J : ℕ) :
    soficTopologicalEntropy (markerSystem ψ L Y) c ≤
      ((∑ i, (∑ κ ∈ classesBelow (p := p) J, γ i κ / ((p : ℝ) ^ 2) ^ (κ.1.1 + 1) +
        Real.log ((p : ℝ) ^ d) / ((p : ℝ) ^ 2) ^ J) : ℝ) : EReal) := by
  let C : ℝ := ((p : ℝ) ^ 2) ^ J * (((p : ℝ) ^ 2) ^ J + 2)
  let q : Λ → MarkerClass p → ℝ := fun i κ =>
    Nat.card (((W₀ i κ → Fin d → ZMod p) ⧸ P i κ) × (Fin d → ZMod p))
  let f : ℝ → ℝ := fun δ => binEntropy δ + (0 + δ) * Real.log ((p : ℝ) ^ 2) +
    ∑ i, (∑ κ ∈ classesBelow (p := p) J, (binEntropy δ + δ * Real.log (q i κ) +
      (1 + C * δ) / ((p : ℝ) ^ 2) ^ (κ.1.1 + 1) * γ i κ) +
      (1 + C * δ) / ((p : ℝ) ^ 2) ^ J * Real.log ((p : ℝ) ^ d))
  have hf : ContinuousAt f 0 := by
    have hc : Continuous fun δ : ℝ => 1 + C * δ := continuous_const.add
      (continuous_const.mul continuous_id)
    refine Continuous.continuousAt ?_
    refine (binEntropy_continuous.add ((continuous_const.add continuous_id).mul
      continuous_const)).add (continuous_finsetSum _ fun i _ =>
        (continuous_finsetSum _ fun κ _ => (binEntropy_continuous.add
          (continuous_id.mul continuous_const)).add ((hc.div_const _).mul continuous_const)).add
            ((hc.div_const _).mul continuous_const))
  have hf0 : f 0 = ∑ i, (∑ κ ∈ classesBelow (p := p) J, γ i κ / ((p : ℝ) ^ 2) ^ (κ.1.1 + 1) +
      Real.log ((p : ℝ) ^ d) / ((p : ℝ) ^ 2) ^ J) := by
    simp only [f, binEntropy_zero, zero_add, zero_mul, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    · exact Finset.sum_congr rfl fun κ _ => by ring
    · ring
  rw [← hf0]
  refine le_of_le_tendsto_halving hf fun δ hδ0 hδ => ?_
  unfold soficTopologicalEntropy
  refine (iInf_le _ (upperWindow W₀ (σ : Γ) (c₀ : Γ) J)).trans
    ((iInf_le _ δ).trans ((iInf_le _ hδ0).trans ?_))
  let r : ℕ → ℝ := fun j => markerUpperExponent (Λ := Λ) (p := p) (d := d) J (c j).index
    (orbitRepresentatives (N := c j) (c₀ : Γ)).card δ q
    (fun i κ => Nat.card (windowMicrostates (c j) (L i κ) (W₀ i κ) (P i κ))) / (c j).index
  have hℓ : ∀ i κ, Tendsto (fun j => Real.log (Nat.card (windowMicrostates (c j) (L i κ)
      (W₀ i κ) (P i κ))) / (c j).index) atTop (𝓝 (γ i κ)) := by
    intro i κ
    simp_rw [log_card_windowMicrostates_div_index]
    exact hup i κ
  have hT := tendsto_card_orbitRepresentatives_div (c := c) (c₀ : Γ) hord
  have hr : Tendsto r atTop (𝓝 (f δ)) := by
    have e : r = fun j => binEntropy δ + (((orbitRepresentatives (N := c j) (c₀ : Γ)).card : ℝ) /
        (c j).index + δ) * Real.log ((p : ℝ) ^ 2) +
        ∑ i, (∑ κ ∈ classesBelow (p := p) J, (binEntropy δ + δ * Real.log (q i κ) +
          (1 + C * δ) / ((p : ℝ) ^ 2) ^ (κ.1.1 + 1) *
            (Real.log (Nat.card (windowMicrostates (c j) (L i κ) (W₀ i κ) (P i κ))) /
              (c j).index)) +
          (1 + C * δ) / ((p : ℝ) ^ 2) ^ J * Real.log ((p : ℝ) ^ d)) := by
      funext j
      exact markerUpperExponent_div J
        (Nat.cast_ne_zero.mpr Subgroup.FiniteIndex.index_ne_zero) _ δ q _
    rw [e]
    exact (tendsto_const_nhds.add ((hT.add tendsto_const_nhds).mul_const _)).add
      (tendsto_finsetSum _ fun i _ => (tendsto_finsetSum _ fun κ _ =>
        tendsto_const_nhds.add ((hℓ i κ).const_mul _)).add tendsto_const_nhds)
  have hrE : Tendsto (fun j => (r j : EReal)) atTop (𝓝 (f δ : EReal)) :=
    (continuous_coe_real_ereal.tendsto _).comp hr
  rw [← hrE.limsup_eq]
  refine limsup_le_limsup (Eventually.of_forall fun j => ?_)
  have hbound := card_topologicalMicrostates_markerSystem_le ψ hL hψ hYZ hσ hc₀ (c j) J hδ0 hδ
  refine (log_natCast_div_le (exp_pos _) hbound).trans (le_of_eq ?_)
  rw [Real.log_exp]

end B0175
