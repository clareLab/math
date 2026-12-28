module

public import B0175.Entropy.MarkerLowerCount

@[expose] public section

namespace B0175

open MeasureTheory Filter Topology

section Entropy

variable {p : ℕ} [Fact p.Prime] {Γ : Type*} [Group Γ] [Countable Γ] {M : Subgroup Γ}
  (ψ : M →* Multiplicative ℤ) {Λ : Type*} [Fintype Λ] {d : ℕ}
  {L : Λ → MarkerClass p → Subgroup Γ} {Y : ∀ i κ, AddSubgroup (L i κ → Fin d → ZMod p)}
  (hL : ∀ i κ, L i κ ≤ M) (hψ : ∀ i κ (m : M), (m : Γ) ∈ L i κ → ψ m = 1)
  (hYc : ∀ i κ, IsClosed (Y i κ : Set (L i κ → Fin d → ZMod p)))
  (hY : ∀ i κ, ∀ l₀ : L i κ, ∀ y ∈ Y i κ, (fun l => y (l₀ * l)) ∈ Y i κ)

omit [Countable Γ] in
theorem finite_markerRandomness (N : Subgroup Γ) [Finite (Γ ⧸ N)] (j J : ℕ)
    (C : ∀ i κ, AddSubgroup (L i κ → Fin d → ZMod p)) :
    Finite (MarkerRandomness M N j L C J) := by
  have : Finite (MulAction.orbitRel.Quotient M (Γ ⧸ N)) := Quotient.finite _
  have : ∀ i (κ : classesBelow (p := p) J), Finite (exactSubgroup N (L i κ) (C i κ)) :=
    fun _ _ => Subtype.finite
  have : Finite ((i : Λ) → (κ : classesBelow (p := p) J) → exactSubgroup N (L i κ) (C i κ)) :=
    inferInstance
  infer_instance

omit [Group Γ] [Countable Γ] in
theorem finite_patterns (W : Finset Γ) : Finite (W → Fin (p ^ 2) × (Λ → Fin d → ZMod p)) := by
  have : Finite (Λ → Fin d → ZMod p) := inferInstance
  have : Finite (Fin (p ^ 2) × (Λ → Fin d → ZMod p)) := inferInstance
  infer_instance

include hL hψ hY in
theorem le_soficMeasureEntropy_markerMeasure {σ : M} (hσ : ψ σ = Multiplicative.ofAdd 1)
    (c : ℕ → Subgroup Γ) [∀ j, (c j).Normal] [∀ j, (c j).FiniteIndex]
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
      ((c j).subgroupOf (L i κ)).index) atTop (𝓝 (γ i κ))) (J : ℕ) :
    ((∑ i, ∑ κ ∈ classesBelow (p := p) J, γ i κ / ((p : ℝ) ^ 2) ^ (κ.1.1 + 1) : ℝ) : EReal) ≤
      soficMeasureEntropy (markerMeasure ψ L Y hYc) c := by
  classical
  unfold soficMeasureEntropy
  refine le_iInf fun W => le_iInf fun δ => le_iInf fun hδ => ?_
  have hb1 : (1 : ℝ) < (p : ℝ) ^ 2 := by
    have : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    nlinarith
  have hβ : ∀ k : ℕ, (0 : ℝ) < ((p : ℝ) ^ 2) ^ k := fun k => pow_pos (by linarith) k
  obtain ⟨J', hJJ', herr⟩ : ∃ J', J ≤ J' ∧ 4 * (W.card : ℝ) / ((p : ℝ) ^ 2) ^ J' ≤ δ := by
    have hlim : Tendsto (fun J' : ℕ => 4 * (W.card : ℝ) / ((p : ℝ) ^ 2) ^ J') atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt hb1)
    obtain ⟨J₀, hJ₀⟩ := (eventually_atTop.mp (hlim.eventually (Iic_mem_nhds hδ)))
    exact ⟨max J J₀, le_max_left _ _, hJ₀ _ (le_max_right _ _)⟩
  have := finite_patterns (p := p) (Λ := Λ) (d := d) W
  let : Fintype (W → Fin (p ^ 2) × (Λ → Fin d → ZMod p)) := Fintype.ofFinite _
  have hlines := tendsto_card_orbits (L := M) (c := c) hsepM
  have hn : Tendsto (fun j => ((c j).index : ℝ)) atTop atTop := by
    refine tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun j => ?_) hlines)
    have h := card_orbits_mul_index (L := M) (N := c j)
    have h0 : (c j).index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
    rw [← h] at h0 ⊢
    exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (right_ne_zero_of_mul h0))
  let s : ℕ → ℝ := fun j => ∑ i, ∑ κ ∈ classesBelow (p := p) J,
      Real.log (Nat.card (C j i κ)) / ((c j).subgroupOf (L i κ)).index /
        ((p : ℝ) ^ 2) ^ (κ.1.1 + 1) - Real.log 2 / (c j).index
  have hs : Tendsto s atTop
      (𝓝 (∑ i, ∑ κ ∈ classesBelow (p := p) J, γ i κ / ((p : ℝ) ^ 2) ^ (κ.1.1 + 1))) := by
    have h1 : Tendsto (fun j => ∑ i, ∑ κ ∈ classesBelow (p := p) J,
        Real.log (Nat.card (C j i κ)) / ((c j).subgroupOf (L i κ)).index /
          ((p : ℝ) ^ 2) ^ (κ.1.1 + 1)) atTop
        (𝓝 (∑ i, ∑ κ ∈ classesBelow (p := p) J, γ i κ / ((p : ℝ) ^ 2) ^ (κ.1.1 + 1))) :=
      tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun κ _ => (hlow i κ).div_const _
    have h2 : Tendsto (fun j => Real.log 2 / ((c j).index : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hn
    have h := h1.sub h2
    rwa [sub_zero] at h
  have hsE : Tendsto (fun j => (s j : EReal)) atTop
      (𝓝 ((∑ i, ∑ κ ∈ classesBelow (p := p) J, γ i κ / ((p : ℝ) ^ 2) ^ (κ.1.1 + 1) : ℝ) :
        EReal)) := (continuous_coe_real_ereal.tendsto _).comp hs
  rw [← hsE.limsup_eq]
  refine limsup_le_limsup ?_
  have hl16 : ∀ᶠ j in atTop, 16 * (Fintype.card (W → Fin (p ^ 2) × (Λ → Fin d → ZMod p)) :
      ℝ) ^ 3 * (W.card : ℝ) ^ 2 ≤ δ ^ 2 * Nat.card (MulAction.orbitRel.Quotient M (Γ ⧸ c j)) :=
    ((tendsto_natCast_atTop_atTop.comp hlines).const_mul_atTop (by positivity)).eventually
      (eventually_ge_atTop _)
  have hB := eventually_not_mem_sup hsepM (windowBlocks M W)
  have hLs : ∀ᶠ j in atTop, ∀ i (κ : classesBelow (p := p) J'),
      ∀ a ∈ W.image (fun w : Γ => (w : Γ ⧸ L i κ)), ∀ b ∈ W.image (fun w : Γ => (w : Γ ⧸ L i κ)),
        a ≠ b → a.out⁻¹ * b.out ∉ L i κ ⊔ c j :=
    eventually_all.mpr fun i => eventually_all.mpr fun κ =>
      eventually_not_mem_sup (hsep i κ) _
  have hPs : ∀ᶠ j in atTop, ∀ i (κ : classesBelow (p := p) J'),
      (fun y : L i κ → Fin d → ZMod p => fun f : offsetSet (L i κ) W => y f) ''
          (C j i κ : Set _) =
        (fun y : L i κ → Fin d → ZMod p => fun f : offsetSet (L i κ) W => y f) ''
          (Y i κ : Set _) :=
    eventually_all.mpr fun i => eventually_all.mpr fun κ => hpat i κ _
  filter_upwards [eventually_ge_atTop J', hl16, hB, hLs, hPs] with j hj hl hBj hLj hPj
  let := Fintype.ofFinite (Γ ⧸ c j)
  have := finite_markerRandomness (p := p) (M := M) (Λ := Λ) (d := d) (c j) j J' (C j)
  let := Fintype.ofFinite (MarkerRandomness M (c j) j L (C j) J')
  have hσj : psiResidue (p := p) ψ j σ = 1 := by simp [psiResidue, hσ]
  have hcount := log_card_measureMicrostates_ge ψ hL hψ hYc hY (c j) j J' (C j) (hCinv j)
    (hCper j) hPj hj hδ (hψc j) hσj (hCfin j) hBj hLj herr hl
  have hidx : ((c j).index : ℝ) = Fintype.card (Γ ⧸ c j) := by
    rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  have hnpos : (0 : ℝ) < (c j).index :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero)
  have hsub : classesBelow (p := p) J ⊆ classesBelow (p := p) J' := fun κ hκ =>
    mem_classesBelow.2 (lt_of_lt_of_le (mem_classesBelow.1 hκ) hJJ')
  have hterm : ∀ i (κ : MarkerClass p), 0 ≤ (Fintype.card (Γ ⧸ c j) : ℝ) /
      ((p : ℝ) ^ 2) ^ (κ.1.1 + 1) *
        (Real.log (Nat.card (C j i κ)) / ((c j).subgroupOf (L i κ)).index) := by
    intro i κ
    have := hCfin j i κ
    have h1 : (1 : ℝ) ≤ Nat.card (C j i κ) := Nat.one_le_cast.mpr Nat.card_pos
    have h2 := Real.log_nonneg h1
    have h3 := hβ (κ.1.1 + 1)
    positivity
  have hmono : ∑ i, ∑ κ ∈ classesBelow (p := p) J, (Fintype.card (Γ ⧸ c j) : ℝ) /
      ((p : ℝ) ^ 2) ^ (κ.1.1 + 1) *
        (Real.log (Nat.card (C j i κ)) / ((c j).subgroupOf (L i κ)).index) ≤
      ∑ i, ∑ κ ∈ classesBelow (p := p) J', (Fintype.card (Γ ⧸ c j) : ℝ) /
        ((p : ℝ) ^ 2) ^ (κ.1.1 + 1) *
          (Real.log (Nat.card (C j i κ)) / ((c j).subgroupOf (L i κ)).index) :=
    Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun κ _ _ => hterm i κ
  have hns : (c j).index * s j ≤
      Real.log (Nat.card (measureMicrostates (markerMeasure ψ L Y hYc) (c j) W δ)) := by
    have e : ((c j).index : ℝ) * s j = ∑ i, ∑ κ ∈ classesBelow (p := p) J,
        (Fintype.card (Γ ⧸ c j) : ℝ) / ((p : ℝ) ^ 2) ^ (κ.1.1 + 1) *
          (Real.log (Nat.card (C j i κ)) / ((c j).subgroupOf (L i κ)).index) - Real.log 2 := by
      simp only [s]
      rw [mul_sub, Finset.mul_sum, mul_div_cancel₀ _ hnpos.ne']
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun κ _ => ?_
      rw [← hidx]
      ring
    rw [e]
    linarith
  have hg := card_le_two_mul_card_good ψ hL hψ hYc hY (c j) j J' (C j) (hCinv j) (hCper j) hPj
    hj hδ (hψc j) hBj hLj herr hl
  have hΩpos : 0 < Nat.card (measureMicrostates (markerMeasure ψ L Y hYc) (c j) W δ) := by
    have hE1 : (1 : ℝ) ≤ Fintype.card (MarkerRandomness M (c j) j L (C j) J') :=
      Nat.one_le_cast.mpr Fintype.card_pos
    have hpos : 0 < (Finset.univ.filter fun e : MarkerRandomness M (c j) j L (C j) J' =>
        markerMicrostate ψ (c j) j L (C j) J' e ∈
          measureMicrostates (markerMeasure ψ L Y hYc) (c j) W δ).card := by
      have : (0 : ℝ) < ((Finset.univ.filter fun e : MarkerRandomness M (c j) j L (C j) J' =>
          markerMicrostate ψ (c j) j L (C j) J' e ∈
            measureMicrostates (markerMeasure ψ L Y hYc) (c j) W δ).card : ℝ) := by linarith
      exact_mod_cast this
    obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
    have hmem := (Finset.mem_filter.mp he).2
    have : Finite (measureMicrostates (markerMeasure ψ L Y hYc) (c j) W δ) := Set.toFinite _
    have : Nonempty (measureMicrostates (markerMeasure ψ L Y hYc) (c j) W δ) := ⟨⟨_, hmem⟩⟩
    exact Nat.card_pos
  have hB : Real.exp ((c j).index * s j) ≤
      Nat.card (measureMicrostates (markerMeasure ψ L Y hYc) (c j) W δ) := by
    rw [← Real.exp_log (Nat.cast_pos.mpr hΩpos)]
    exact Real.exp_le_exp.mpr hns
  have h := le_log_natCast_div (n := (c j).index) (Real.exp_pos _) hB
  rw [Real.log_exp, mul_div_cancel_left₀ _ hnpos.ne'] at h
  exact h

end Entropy

end B0175
