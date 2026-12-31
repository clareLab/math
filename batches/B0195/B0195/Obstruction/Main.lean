module

public import B0195.Obstruction.FiniteIndex

public section

namespace B0195

open Finset B0135 MeasureTheory Filter
open scoped Pointwise

variable {G : Type*} [Group G] {H : Subgroup G}

theorem sum_sq_lt_one_of_not_dirac {Z L : Type*} [MeasurableSpace Z] [Fintype L] (μ : Measure Z)
    [IsProbabilityMeasure μ] (p : Z → L) (hp : ∀ ℓ, MeasurableSet (p ⁻¹' {ℓ}))
    (hnot : ∀ ℓ, μ (p ⁻¹' {ℓ}) ≠ 1) : ∑ a, (μ (p ⁻¹' {a})).toReal ^ 2 < 1 := by
  classical
  have hsum : ∑ a, (μ (p ⁻¹' {a})).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun a _ => measure_ne_top _ _),
      sum_measure_preimage_singleton _ fun a _ => hp a, coe_univ, Set.preimage_univ,
      measure_univ, ENNReal.toReal_one]
  have hle : ∀ a, (μ (p ⁻¹' {a})).toReal ^ 2 ≤ (μ (p ⁻¹' {a})).toReal := by
    intro a
    have h0 : 0 ≤ (μ (p ⁻¹' {a})).toReal := ENNReal.toReal_nonneg
    have h1 : (μ (p ⁻¹' {a})).toReal ≤ 1 := by
      rw [← ENNReal.toReal_one]
      exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
    nlinarith
  obtain ⟨a, ha⟩ : ∃ a, 0 < (μ (p ⁻¹' {a})).toReal := by
    by_contra h
    push Not at h
    have : ∑ a, (μ (p ⁻¹' {a})).toReal ≤ 0 := Finset.sum_nonpos fun a _ => h a
    linarith
  have hlt : (μ (p ⁻¹' {a})).toReal ^ 2 < (μ (p ⁻¹' {a})).toReal := by
    have h1 : (μ (p ⁻¹' {a})).toReal < 1 := by
      have h1' : (μ (p ⁻¹' {a})).toReal ≤ 1 := by
        rw [← ENNReal.toReal_one]
        exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
      refine lt_of_le_of_ne h1' fun h => hnot a ?_
      rwa [ENNReal.toReal_eq_one_iff] at h
    nlinarith
  calc ∑ a, (μ (p ⁻¹' {a})).toReal ^ 2 < ∑ a, (μ (p ⁻¹' {a})).toReal :=
        Finset.sum_lt_sum (fun a _ => hle a) ⟨a, mem_univ a, hlt⟩
    _ = 1 := hsum

theorem exists_le_of_closed_finiteIndex {c : ℕ → Subgroup G} (hc : IsResidualChain c)
    (hcl : ⨅ j, (H ⊔ c j) = H) (hidx : H.index ≠ 0) : ∃ J, c J ≤ H := by
  have hmul : ∀ j, H.relIndex (H ⊔ c j) * (H ⊔ c j).index = H.index := fun j =>
    Subgroup.relIndex_mul_index le_sup_left
  have hfin : ∀ j, (H ⊔ c j).FiniteIndex := fun j =>
    ⟨fun h0 => hidx (by rw [← hmul j, h0, mul_zero])⟩
  have hB : ∀ j, (H ⊔ c j).index ≤ H.index := fun j =>
    Nat.le_of_dvd (Nat.pos_of_ne_zero hidx) (Dvd.intro_left _ (hmul j))
  have hanti : Antitone fun j => H ⊔ c j := fun i j hij => sup_le_sup_left (hc.2.2.1 hij) H
  obtain ⟨J, hJ⟩ := exists_eq_of_antitone_index_le _ hanti hfin hB
  refine ⟨J, (le_sup_right : c J ≤ H ⊔ c J).trans (le_of_le_of_eq (le_iInf fun j => ?_) hcl)⟩
  rcases le_total J j with h | h
  · exact (hJ j h).ge
  · exact hanti h

theorem eventually_lt_card_quotient {c : ℕ → Subgroup G} (hc : IsResidualChain c)
    [Infinite H] (M : ℕ) : ∀ᶠ k in atTop, M < Nat.card (H ⧸ (c k).subgroupOf H) := by
  have hfin : ∀ k, ((c k).subgroupOf H).FiniteIndex := fun k => by
    have := hc.1 k
    have := hc.2.1 k
    have := finite_quotient_subgroupOf H (c k)
    exact ⟨Subgroup.index_ne_zero_of_finite⟩
  have hanti : Antitone fun k => (c k).subgroupOf H := fun i j hij h hh =>
    Subgroup.mem_subgroupOf.2 (hc.2.2.1 hij (Subgroup.mem_subgroupOf.1 hh))
  by_contra hnot
  rw [Filter.not_eventually] at hnot
  have hall : ∀ k, ((c k).subgroupOf H).index ≤ M := by
    intro k
    obtain ⟨k', hk', hk'M⟩ := Filter.frequently_atTop.1 hnot k
    have hmul := Subgroup.relIndex_mul_index (hanti hk')
    have h0 := (hfin k').index_ne_zero
    have : ((c k).subgroupOf H).index ≤ ((c k').subgroupOf H).index :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero h0) (Dvd.intro_left _ hmul)
    exact this.trans (not_lt.1 hk'M)
  obtain ⟨K, hK⟩ := exists_eq_of_antitone_index_le _ hanti hfin hall
  have hbot : (c K).subgroupOf H = ⊥ := by
    refine le_bot_iff.1 fun h hh => ?_
    have hmem : (h : G) ∈ ⨅ k, c k := Subgroup.mem_iInf.2 fun k => by
      rcases le_total K k with hk | hk
      · rw [← hK k hk] at hh
        exact Subgroup.mem_subgroupOf.1 hh
      · exact hc.2.2.1 hk (Subgroup.mem_subgroupOf.1 hh)
    rw [hc.2.2.2, Subgroup.mem_bot] at hmem
    exact Subgroup.mem_bot.2 (Subtype.ext hmem)
  have := (hfin K).index_ne_zero
  rw [hbot, Subgroup.index_bot, Nat.card_eq_zero_of_infinite] at this
  exact this rfl

theorem coinduced_eq_bot_of_quotient {G : Type} [Group G] {H : Subgroup G} {c : ℕ → Subgroup G}
    (hc : IsResidualChain c) (hexp : UniformExpansion H c) :
    H ≠ ⊤ → ∀ k, c k ≤ H → H.index < Nat.card (H ⧸ (c k).subgroupOf H) ^ (H.index - 1) →
      ∀ (Z : Type) [MeasurableSpace Z] [MulAction H Z] (μ : Measure Z) [IsProbabilityMeasure μ]
        (p : Z → H ⧸ (c k).subgroupOf H),
        (∀ h : H, Measurable (h • · : Z → Z)) → (∀ h : H, μ.map (h • ·) = μ) →
        (∀ x, MeasurableSet (p ⁻¹' {x})) → (∀ (h : H) (z : Z), p (h • z) = h • p z) →
        (∀ x, μ (p ⁻¹' {x}) = ((Nat.card (H ⧸ (c k).subgroupOf H) : ENNReal))⁻¹) →
        partitionEntropy (Γ := G) (fun j => G ⧸ c j) (coinducedSpaceMeasure H μ) = ⊥ := by
  intro hne k hkH hdm Z _ _ μ _ p hact _ hp hpe hν
  classical
  have := hc.1 k
  have := hc.2.1 k
  have : H.FiniteIndex := Subgroup.finiteIndex_of_le hkH
  have hidx : H.index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  have hm2 : 2 ≤ H.index := by
    have h1 : H.index ≠ 1 := fun h => hne (Subgroup.index_eq_one.1 h)
    omega
  have := finite_quotient_subgroupOf H (c k)
  let _ : Fintype (H ⧸ (c k).subgroupOf H) := Fintype.ofFinite _
  let _ : Fintype (G ⧸ H) := Fintype.ofFinite _
  have := (hc.1 k).subgroupOf H
  have hL : ∀ h ∈ (c k).subgroupOf H, ∀ ℓ : H ⧸ (c k).subgroupOf H, h • ℓ = ℓ :=
    fun h hh ℓ => quotient_smul_eq_self hh ℓ
  have hcard : Nat.card (G ⧸ c k) = Nat.card (H ⧸ (c k).subgroupOf H) * H.index :=
    (Subgroup.relIndex_mul_index hkH).symm
  have hd : Nat.card (G ⧸ c k) <
      Fintype.card (H ⧸ (c k).subgroupOf H) ^ Fintype.card (G ⧸ H) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard]
    show Nat.card (H ⧸ (c k).subgroupOf H) * H.index <
      Nat.card (H ⧸ (c k).subgroupOf H) ^ H.index
    set d := Nat.card (H ⧸ (c k).subgroupOf H)
    have hd1 : 0 < d := Nat.card_pos
    calc d * H.index < d * d ^ (H.index - 1) := Nat.mul_lt_mul_of_pos_left hdm hd1
      _ = d ^ H.index := by
        rw [← pow_succ']
        congr 1
        omega
  obtain ⟨W, ε, hε, hev⟩ := microstates_empty_of_finiteIndex hact hc hexp hkH μ hL hd p hp
    hpe (fun x => by rw [hν x, Nat.card_eq_fintype_card])
  exact partitionEntropy_coinduced_eq_bot hact μ c hc.2.1 _ W hε hev

theorem coinduced_entropy_obstruction : CoinducedEntropyObstruction := by
  intro G _ H c hc hexp
  refine ⟨?_, ?_⟩
  · intro hne Z _ _ μ _ L _ _ p hact _ hp hpe hk hnot
    classical
    obtain ⟨k, hk⟩ := hk
    obtain ⟨g, hg, hgH⟩ : ∃ g ∈ ⨅ j, (H ⊔ c j), g ∉ H := by
      by_contra h
      push Not at h
      exact hne (le_antisymm h (le_iInf fun j => le_sup_left))
    obtain ⟨W, ε, hε, hev⟩ := microstates_empty_of_not_closed hact hc hexp μ p hp hpe hk
      (sum_sq_lt_one_of_not_dirac μ p hp hnot) hg hgH
    exact partitionEntropy_coinduced_eq_bot hact μ c hc.2.1 _ W hε hev
  · intro k hkH Z _ _ μ _ L _ _ p hact _ hp hpe hL hd hν
    classical
    have := hc.2.1 k
    have : H.FiniteIndex := Subgroup.finiteIndex_of_le hkH
    let _ : Fintype (G ⧸ H) := Fintype.ofFinite _
    obtain ⟨W, ε, hε, hev⟩ := microstates_empty_of_finiteIndex hact hc hexp hkH μ hL
      (by rwa [← Nat.card_eq_fintype_card (α := G ⧸ H)]) p hp hpe hν
    exact partitionEntropy_coinduced_eq_bot hact μ c hc.2.1 _ W hε hev

end B0195
