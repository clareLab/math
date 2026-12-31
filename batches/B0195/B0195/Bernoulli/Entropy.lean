module

public import B0195.Bernoulli.Lower

@[expose] public section

namespace B0195

open Finset B0135 MeasureTheory Filter ProbabilityTheory MulAction

theorem eventually_le_card_quotient {G : Type} [Group G] {H : Subgroup G} {c : ℕ → Subgroup G}
    (hc : IsResidualChain c) [Infinite H] (M : ℕ) :
    ∀ᶠ j in atTop, M ≤ Nat.card (G ⧸ c j) := by
  filter_upwards [eventually_lt_card_quotient (H := H) hc M] with j hj
  have := hc.1 j
  have := hc.2.1 j
  have := finite_orbits H (c j)
  rw [card_quotient_eq_mul H (c j)]
  have h1 : 1 ≤ Nat.card (orbitRel.Quotient H (G ⧸ c j)) := Nat.card_pos
  nlinarith

theorem le_relMeasureEntropyOn_bernoulliPartition {G : Type} [Group G] {H : Subgroup G}
    {c : ℕ → Subgroup G} (hc : IsResidualChain c) [Infinite H] {L B : Type} [MulAction H L]
    [MeasurableSpace L] [MeasurableSingletonClass L] [Fintype L] [DecidableEq L] [Nonempty L]
    [IsPretransitive H L] [MeasurableSpace B] [MeasurableSingletonClass B] [Fintype B]
    [DecidableEq B] [Nonempty B] {k : ℕ} (hk : ∀ h ∈ (c k).subgroupOf H, ∀ ℓ : L, h • ℓ = ℓ) :
    ((Real.log (Fintype.card B) : ℝ) : EReal) ≤ relMeasureEntropyOn (fun j => G ⧸ c j)
      ((bernoulliProductMeasure H L B).map
        (partitionName (Γ := H) (bernoulliPartition H L B))) id := by
  classical
  rw [relMeasureEntropyOn_eq]
  refine le_iInf fun W => le_iInf fun ε => le_iInf fun hε => ?_
  refine ereal_le_of_forall_pos_le_add fun η hη => ?_
  have hlB0 : 0 ≤ Real.log (Fintype.card B) := Real.log_natCast_nonneg _
  have hev : ∀ᶠ j in atTop, ((Real.log (Fintype.card B) - η : ℝ) : EReal) ≤
      logCard ((fun φ : (G ⧸ c j) → (bernoulliPartition H L B).ι => id ∘ φ) ''
        measureMicrostatesOn (G ⧸ c j) ((bernoulliProductMeasure H L B).map
          (partitionName (Γ := H) (bernoulliPartition H L B))) W ε).ncard /
        (Nat.card (G ⧸ c j) : EReal) := by
    filter_upwards [injOn_eventually (H := H) hc (W.image fun w => w⁻¹),
      eventually_le_card_quotient (H := H) hc
        (⌈2 * (Nat.card (W → L × B) : ℝ) * W.card ^ 2 / ε ^ 2⌉₊ + ⌈Real.log 2 / η⌉₊),
      eventually_ge_atTop k] with j hj hjn hjk
    have := hc.1 j
    have := hc.2.1 j
    let _ : Fintype (G ⧸ c j) := Fintype.ofFinite _
    have hLj : ∀ h ∈ (c j).subgroupOf H, ∀ ℓ : L, h • ℓ = ℓ := fun h hh =>
      hk h (Subgroup.mem_subgroupOf.2 (hc.2.2.1 hjk (Subgroup.mem_subgroupOf.1 hh)))
    have hinjW : ∀ v : G ⧸ c j, Set.InjOn (fun w : H => w⁻¹ • v) (W : Set H) := by
      intro v a ha b hb hab
      exact inv_injective (hj v (mem_coe.2 (mem_image_of_mem _ ha))
        (mem_coe.2 (mem_image_of_mem _ hb)) hab)
    have hn1 : 2 * (Nat.card (W → L × B) : ℝ) * W.card ^ 2 / ε ^ 2 ≤ Nat.card (G ⧸ c j) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_add_right _ _).trans hjn)
    have hn2 : Real.log 2 / η ≤ Nat.card (G ⧸ c j) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_add_left _ _).trans hjn)
    have hcount := pow_le_two_mul_ncard_microstates (c j) hLj W hinjW hε hn1
    set Mic := measureMicrostatesOn (G ⧸ c j) ((bernoulliProductMeasure H L B).map
      (partitionName (Γ := H) (bernoulliPartition H L B))) W ε with hMic
    have hM : ((fun φ : (G ⧸ c j) → (bernoulliPartition H L B).ι => id ∘ φ) '' Mic).ncard =
        Mic.ncard := Set.ncard_image_of_injective _ fun a b h => h
    rw [hM]
    have hnpos : (0 : ℝ) < Nat.card (G ⧸ c j) := Nat.cast_pos.2 Nat.card_pos
    have hB1 : (1 : ℝ) ≤ Fintype.card B := by exact_mod_cast Fintype.card_pos
    have hpow1 : (1 : ℝ) ≤ (Fintype.card B : ℝ) ^ Nat.card (G ⧸ c j) := one_le_pow₀ hB1
    have hMpos : (0 : ℝ) < Mic.ncard := by linarith
    have hM0 : Mic.ncard ≠ 0 := by
      intro h0
      rw [h0, Nat.cast_zero] at hMpos
      exact lt_irrefl 0 hMpos
    rw [logCard_div_eq hM0, EReal.coe_le_coe_iff, le_div_iff₀ hnpos]
    have hlog : (Nat.card (G ⧸ c j) : ℝ) * Real.log (Fintype.card B) - Real.log 2 ≤
        Real.log Mic.ncard := by
      have h1 : Real.log ((Fintype.card B : ℝ) ^ Nat.card (G ⧸ c j) / 2) ≤
          Real.log Mic.ncard := Real.log_le_log (by positivity) (by linarith)
      rw [Real.log_div (by positivity) (by norm_num), Real.log_pow] at h1
      exact h1
    have h2 : Real.log 2 ≤ η * Nat.card (G ⧸ c j) := by
      rw [div_le_iff₀ hη] at hn2
      linarith
    nlinarith
  have hlim := le_limsup_of_frequently_le hev.frequently (by isBoundedDefault)
  calc ((Real.log (Fintype.card B) : ℝ) : EReal)
      = (η : EReal) + ((Real.log (Fintype.card B) - η : ℝ) : EReal) := by
        rw [← EReal.coe_add]
        congr 1
        ring
    _ ≤ _ := add_le_add le_rfl hlim

theorem partitionEntropy_bernoulliProduct {G : Type} [Group G] {H : Subgroup G}
    {c : ℕ → Subgroup G} (hc : IsResidualChain c) [Infinite H] {L B : Type} [MulAction H L]
    [MeasurableSpace L] [MeasurableSingletonClass L] [Fintype L] [Nonempty L]
    [IsPretransitive H L] [MeasurableSpace B] [MeasurableSingletonClass B] [Fintype B]
    [Nonempty B] {k : ℕ} (hk : ∀ h ∈ (c k).subgroupOf H, ∀ ℓ : L, h • ℓ = ℓ) :
    partitionEntropy (Γ := H) (fun j => G ⧸ c j) (bernoulliProductMeasure H L B) =
      (Real.log (Fintype.card B) : EReal) := by
  classical
  have hfin : ∀ j, Finite (G ⧸ c j) := fun j => by
    have := hc.2.1 j
    infer_instance
  rw [partitionEntropy_eq_of_generator measurable_bernoulliProduct_smul _ _
    bernoulliProductMeasure_map_smul (bernoulliPartition H L B)
    generateFrom_codeCylinders_bernoulliPartition]
  exact le_antisymm (relMeasureEntropyOn_bernoulliPartition_le _ (injOn_eventually hc))
    (le_relMeasureEntropyOn_bernoulliPartition hc hk)

end B0195
