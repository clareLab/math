module

public import B0195.Obstruction.Microstates

public section

namespace B0195

open Finset B0135 MeasureTheory Filter
open scoped Pointwise

variable {G : Type*} [Group G] {H : Subgroup G} {Z : Type*} [MulAction H Z] [MeasurableSpace Z]

theorem ncard_defect_le [DecidableEq G] (hact : ∀ h : H, Measurable (h • · : Z → Z))
    (μ : Measure Z) [IsProbabilityMeasure μ] {L : Type}
    [Fintype L] [DecidableEq L] [MulAction H L] (p : Z → L) (hp : ∀ ℓ, MeasurableSet (p ⁻¹' {ℓ}))
    (hpe : ∀ (h : H) (z : Z), p (h • z) = h • p z) {V : Type*} [Finite V] [MulAction G V]
    (s : H) {ε : ℝ} (hε : 0 ≤ ε)
    {φ : V → (liftPartition (H := H) (fiberPartition p hp)).ι}
    (hφ : φ ∈ measureMicrostatesOn V ((coinducedSpaceMeasure H μ).map
      (partitionName (Γ := G) (liftPartition (fiberPartition p hp))))
      ({1, ((s⁻¹ : H) : G)} : Finset G) ε) :
    ({v | fiberValue (H := H) p hp (φ ((s : G) • v)) ≠
        s • fiberValue (H := H) p hp (φ v)}.ncard : ℝ) ≤
      Nat.card (({1, ((s⁻¹ : H) : G)} : Finset G) →
        (liftPartition (H := H) (fiberPartition p hp)).ι) * ε * Nat.card V := by
  have h1 : (1 : G) ∈ ({1, ((s⁻¹ : H) : G)} : Finset G) := mem_insert_self _ _
  have h2 : ((s⁻¹ : H) : G) ∈ ({1, ((s⁻¹ : H) : G)} : Finset G) :=
    mem_insert_of_mem (mem_singleton_self _)
  have := isProbabilityMeasure_coinducedSpaceMeasure hact μ
  have h := ncard_pattern_le _ _ hε hφ (fun a => fiberValue (H := H) p hp (a ⟨_, h2⟩) ≠
    s • fiberValue (H := H) p hp (a ⟨_, h1⟩))
  have e1 : {v | (fun a : ({1, ((s⁻¹ : H) : G)} : Finset G) →
      (liftPartition (H := H) (fiberPartition p hp)).ι =>
        fiberValue (H := H) p hp (a ⟨_, h2⟩) ≠ s • fiberValue (H := H) p hp (a ⟨_, h1⟩))
        (restrictPattern _ (nameOn φ v))} =
      {v | fiberValue (H := H) p hp (φ ((s : G) • v)) ≠ s • fiberValue (H := H) p hp (φ v)} := by
    ext v
    simp [restrictPattern, nameOn]
  rw [e1, map_fiber_restrict_apply] at h
  have e2 : {y : CoinducedSpace H Z | (fun a : ({1, ((s⁻¹ : H) : G)} : Finset G) →
      (liftPartition (H := H) (fiberPartition p hp)).ι =>
        fiberValue (H := H) p hp (a ⟨_, h2⟩) ≠ s • fiberValue (H := H) p hp (a ⟨_, h1⟩))
        (fun w => p (y.1 w))} = ∅ := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
    show p (y.1 ((s⁻¹ : H) : G)) = s • p (y.1 1)
    rw [coinducedSpace_apply_mem y s⁻¹, hpe, inv_inv]
  rw [e2, measure_empty, ENNReal.toReal_zero, zero_add] at h
  exact h

theorem ncard_relation_le [DecidableEq G] (hact : ∀ h : H, Measurable (h • · : Z → Z))
    (μ : Measure Z) [IsProbabilityMeasure μ] {L : Type}
    [Fintype L] [DecidableEq L] [MulAction H L] (p : Z → L) (hp : ∀ ℓ, MeasurableSet (p ⁻¹' {ℓ}))
    (hpe : ∀ (h : H) (z : Z), p (h • z) = h • p z) {V : Type*} [Finite V] [MulAction G V]
    {g : G} (hg : g ∉ H) (h' : H) {ε : ℝ} (hε : 0 ≤ ε)
    {φ : V → (liftPartition (H := H) (fiberPartition p hp)).ι}
    (hφ : φ ∈ measureMicrostatesOn V ((coinducedSpaceMeasure H μ).map
      (partitionName (Γ := G) (liftPartition (fiberPartition p hp))))
      ({1, g} : Finset G) ε) :
    ({v | fiberValue (H := H) p hp (φ (g⁻¹ • v)) =
        h' • fiberValue (H := H) p hp (φ v)}.ncard : ℝ) ≤
      (∑ a, (μ (p ⁻¹' {a})).toReal ^ 2 + Nat.card (({1, g} : Finset G) →
        (liftPartition (H := H) (fiberPartition p hp)).ι) * ε) * Nat.card V := by
  have h1 : (1 : G) ∈ ({1, g} : Finset G) := mem_insert_self _ _
  have h2 : g ∈ ({1, g} : Finset G) := mem_insert_of_mem (mem_singleton_self _)
  have := isProbabilityMeasure_coinducedSpaceMeasure hact μ
  have h := ncard_pattern_le _ _ hε hφ (fun a => fiberValue (H := H) p hp (a ⟨_, h2⟩) =
    h' • fiberValue (H := H) p hp (a ⟨_, h1⟩))
  have e1 : {v | (fun a : ({1, g} : Finset G) →
      (liftPartition (H := H) (fiberPartition p hp)).ι =>
        fiberValue (H := H) p hp (a ⟨_, h2⟩) = h' • fiberValue (H := H) p hp (a ⟨_, h1⟩))
        (restrictPattern _ (nameOn φ v))} =
      {v | fiberValue (H := H) p hp (φ (g⁻¹ • v)) = h' • fiberValue (H := H) p hp (φ v)} := by
    ext v
    simp [restrictPattern, nameOn]
  rw [e1, map_fiber_restrict_apply] at h
  refine h.trans (mul_le_mul_of_nonneg_right (add_le_add ?_ le_rfl) (Nat.cast_nonneg _))
  exact measure_coinduced_eq_smul_le hact μ p hp hpe hg h'

theorem microstates_empty_of_not_closed (hact : ∀ h : H, Measurable (h • · : Z → Z))
    {c : ℕ → Subgroup G} (hc : IsResidualChain c) (hexp : UniformExpansion H c)
    (μ : Measure Z) [IsProbabilityMeasure μ] {L : Type} [Fintype L] [DecidableEq L]
    [MulAction H L] (p : Z → L) (hp : ∀ ℓ, MeasurableSet (p ⁻¹' {ℓ}))
    (hpe : ∀ (h : H) (z : Z), p (h • z) = h • p z) {k : ℕ}
    (hk : ∀ h ∈ (c k).subgroupOf H, ∀ ℓ : L, h • ℓ = ℓ)
    (hν : ∑ a, (μ (p ⁻¹' {a})).toReal ^ 2 < 1) {g : G} (hg : g ∈ ⨅ j, (H ⊔ c j))
    (hgH : g ∉ H) :
    ∃ (W : Finset G) (ε : ℝ), 0 < ε ∧ ∀ᶠ j in atTop, measureMicrostatesOn (G ⧸ c j)
      ((coinducedSpaceMeasure H μ).map
        (partitionName (Γ := G) (liftPartition (fiberPartition p hp)))) W ε = ∅ := by
  classical
  obtain ⟨S, κ, hκ, hUE⟩ := hexp
  have := isProbabilityMeasure_coinducedSpaceMeasure hact μ
  have hLne : Nonempty L := ⟨p (MeasureTheory.nonempty_of_isProbabilityMeasure μ).some⟩
  have hιne : Nonempty (liftPartition (H := H) (fiberPartition p hp)).ι := hLne
  let W : Finset G := insert 1 (insert g (S.image fun s => ((s⁻¹ : H) : G)))
  set K : ℝ := (Nat.card (W → (liftPartition (H := H) (fiberPartition p hp)).ι) : ℝ) with hKdef
  have hK1 : 1 ≤ K := by
    have : 0 < Nat.card (W → (liftPartition (H := H) (fiberPartition p hp)).ι) := Nat.card_pos
    rw [hKdef]
    exact_mod_cast this
  set q := ∑ a, (μ (p ⁻¹' {a})).toReal ^ 2 with hq
  set δ := 1 - q with hδdef
  have hδ : 0 < δ := by rw [hδdef]; linarith
  set ε₀ := κ * δ / (2 * K * (κ + 4 * S.card)) with hε₀def
  have hε₀ : 0 < ε₀ := by positivity
  have key : K * ε₀ * (κ + 4 * S.card) = κ * δ / 2 := by
    rw [hε₀def]
    field_simp
  refine ⟨W, ε₀ / (2 * K), by positivity, ?_⟩
  filter_upwards [(eventually_ge_atTop k).and hUE] with j ⟨hjk, hj⟩
  have := hc.1 j
  have := hc.2.1 j
  refine Set.eq_empty_of_forall_notMem fun φ hφ => ?_
  set n : ℝ := (Nat.card (G ⧸ c j) : ℝ) with hndef
  have hn : 0 < n := by rw [hndef]; exact_mod_cast Nat.card_pos
  have hsmall : ∀ W₀ ⊆ W, φ ∈ measureMicrostatesOn (G ⧸ c j)
      ((coinducedSpaceMeasure H μ).map
        (partitionName (Γ := G) (liftPartition (fiberPartition p hp)))) W₀ ε₀ := by
    intro W₀ hW₀
    refine measureMicrostatesOn_subset _ hW₀ (by positivity) ?_ hφ
    rw [Fintype.card_eq_nat_card, ← hKdef, mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  have hcardW : ∀ W₀ ⊆ W, (Nat.card (W₀ → (liftPartition (H := H) (fiberPartition p hp)).ι) : ℝ)
      ≤ K := fun W₀ hW₀ => by
    rw [hKdef]
    exact_mod_cast natCard_fun_le_of_subset hW₀
  let φ' : G ⧸ c j → L := fun v => fiberValue (H := H) p hp (φ v)
  have hA : ∀ s ∈ S, ({v | φ' (s • v) ≠ s • φ' v}.ncard : ℝ) ≤ K * ε₀ * n := by
    intro s hs
    have hW1 : ({1, ((s⁻¹ : H) : G)} : Finset G) ⊆ W := by
      intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · exact mem_insert_self _ _
      · rw [mem_singleton.1 hx]
        exact mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ hs))
    have h := ncard_defect_le hact μ p hp hpe s hε₀.le (hsmall _ hW1)
    have hc' := hcardW _ hW1
    calc ({v | φ' (s • v) ≠ s • φ' v}.ncard : ℝ) ≤ _ := h
      _ ≤ K * ε₀ * n := by
        rw [← hndef]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc' hε₀.le) hn.le
  have hL : ∀ h ∈ (c j).subgroupOf H, ∀ ℓ : L, h • ℓ = ℓ := fun h hh =>
    hk h (Subgroup.mem_subgroupOf.2 (hc.2.2.1 hjk (Subgroup.mem_subgroupOf.1 hh)))
  obtain ⟨ψ, hψ, hrep⟩ := exists_equivariant_near H (c j) hL S hκ hj φ'
  obtain ⟨h', hh'⟩ := smul_eq_smul_of_mem_sup (N := c j) (inv_mem (Subgroup.mem_iInf.1 hg j))
  have hsub : {v | φ' (g⁻¹ • v) = h' • φ' v}ᶜ ⊆
      {v | φ' v ≠ ψ v} ∪ g • {v | φ' v ≠ ψ v} := by
    intro v hv
    by_contra hvD
    simp only [Set.mem_union, not_or, Set.mem_smul_set_iff_inv_smul_mem, Set.mem_ofPred_eq,
      not_not] at hvD
    obtain ⟨h1, h2⟩ := hvD
    apply hv
    show φ' (g⁻¹ • v) = h' • φ' v
    rw [h2, hh' v, hψ, h1]
  have hRc : ({v | φ' (g⁻¹ • v) = h' • φ' v}ᶜ.ncard : ℝ) ≤ 2 * {v | φ' v ≠ ψ v}.ncard := by
    have h1 := Set.ncard_le_ncard hsub
    have h2 := Set.ncard_union_le {v | φ' v ≠ ψ v} (g • {v | φ' v ≠ ψ v})
    rw [Set.ncard_smul_set] at h2
    have : ({v | φ' (g⁻¹ • v) = h' • φ' v}ᶜ.ncard : ℕ) ≤ 2 * {v | φ' v ≠ ψ v}.ncard := by omega
    exact_mod_cast this
  have hRsum := Set.ncard_add_ncard_compl {v | φ' (g⁻¹ • v) = h' • φ' v}
  have hR : n - 2 * {v | φ' v ≠ ψ v}.ncard ≤ ({v | φ' (g⁻¹ • v) = h' • φ' v}.ncard : ℝ) := by
    have : ({v | φ' (g⁻¹ • v) = h' • φ' v}.ncard : ℝ) +
        ({v | φ' (g⁻¹ • v) = h' • φ' v}ᶜ.ncard : ℝ) = n := by
      rw [hndef]
      exact_mod_cast hRsum
    linarith
  have hW2 : ({1, g} : Finset G) ⊆ W := by
    intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · exact mem_insert_self _ _
    · rw [mem_singleton.1 hx]
      exact mem_insert_of_mem (mem_insert_self _ _)
  have hE := ncard_relation_le hact μ p hp hpe hgH h' hε₀.le (hsmall _ hW2)
  have hE' : ({v | φ' (g⁻¹ • v) = h' • φ' v}.ncard : ℝ) ≤ (q + K * ε₀) * n := by
    refine hE.trans ?_
    rw [← hndef, ← hq]
    exact mul_le_mul_of_nonneg_right (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (hcardW _ hW2) hε₀.le)) hn.le
  have hsum : ∑ s ∈ S, ({v | φ' (s • v) ≠ s • φ' v}.ncard : ℝ) ≤ S.card * (K * ε₀ * n) := by
    calc ∑ s ∈ S, ({v | φ' (s • v) ≠ s • φ' v}.ncard : ℝ) ≤ ∑ _s ∈ S, K * ε₀ * n :=
          Finset.sum_le_sum hA
      _ = S.card * (K * ε₀ * n) := by rw [Finset.sum_const, nsmul_eq_mul]
  set Dn : ℝ := ({v | φ' v ≠ ψ v}.ncard : ℝ)
  have e1 : κ * (n - 2 * Dn) ≤ κ * ((q + K * ε₀) * n) :=
    mul_le_mul_of_nonneg_left (hR.trans hE') hκ.le
  have e2 : κ * Dn ≤ 2 * (S.card * (K * ε₀ * n)) := hrep.trans (by linarith)
  have e3 : n * (K * ε₀ * (κ + 4 * S.card)) = n * (κ * δ / 2) := by rw [key]
  have e4 : 0 < n * (κ * δ) := by positivity
  have e5 : n * (κ * δ) = n * κ - n * κ * q := by rw [hδdef]; ring
  nlinarith

end B0195
