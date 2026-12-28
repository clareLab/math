module

public import B0175.Statements.Main

public section

namespace B0175

open MeasureTheory Filter

variable {G A : Type*} [Group G]

omit [Group G] in
theorem measurableSet_cylinder [MeasurableSpace A] [MeasurableSingletonClass A] (W : Finset G)
    (π : W → A) : MeasurableSet {x : G → A | ∀ w : W, x w = π w} := by
  have h : {x : G → A | ∀ w : W, x w = π w} = ⋂ w : W, (fun x : G → A => x w) ⁻¹' {π w} := by
    ext x
    simp
  rw [h]
  exact MeasurableSet.iInter fun w => measurable_pi_apply _ (measurableSet_singleton _)

omit [Group G] in
theorem measure_cylinder_eq_zero [MeasurableSpace A] [MeasurableSingletonClass A]
    {μ : Measure (G → A)} [IsProbabilityMeasure μ] {X : Set (G → A)} (hX : μ X = 1)
    {W : Finset G} {π : W → A} (hπ : ∀ x ∈ X, ∃ w : W, x w ≠ π w) :
    μ {x | ∀ w : W, x w = π w} = 0 := by
  have hC := measurableSet_cylinder W π
  have hsub : X ⊆ {x : G → A | ∀ w : W, x w = π w}ᶜ := by
    intro x hx hxC
    obtain ⟨w, hw⟩ := hπ x hx
    exact hw (hxC w)
  have h1 : μ {x : G → A | ∀ w : W, x w = π w}ᶜ = 1 := by
    refine le_antisymm prob_le_one ?_
    rw [← hX]
    exact measure_mono hsub
  exact (prob_compl_eq_one_iff hC).mp h1

theorem measureMicrostates_subset_topologicalMicrostates [Finite A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {μ : Measure (G → A)} [IsProbabilityMeasure μ]
    {X : Set (G → A)} (hX : μ X = 1) (N : Subgroup G) [N.FiniteIndex] (W : Finset G) (δ : ℝ) :
    measureMicrostates μ N W δ ⊆ topologicalMicrostates X N W δ := by
  classical
  intro φ hφ
  have := Fintype.ofFinite A
  have := Fintype.ofFinite (G ⧸ N)
  simp only [measureMicrostates, Set.mem_ofPred_eq] at hφ
  rw [finsum_eq_sum_of_fintype] at hφ
  simp only [topologicalMicrostates, Set.mem_ofPred_eq]
  have hn : (0 : ℝ) < N.index := by
    exact_mod_cast Nat.pos_of_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := N))
  let pat : G ⧸ N → W → A := fun v w => φ ((w : G)⁻¹ • v)
  let s : Finset (G ⧸ N) :=
    Finset.univ.filter fun v => ∀ x ∈ X, ∃ w ∈ W, x w ≠ φ (w⁻¹ • v)
  have key : ∀ π : W → A, ((s.filter fun v => pat v = π).card : ℝ) / N.index ≤
      |(Nat.card {v : G ⧸ N // ∀ w : W, φ ((w : G)⁻¹ • v) = π w} : ℝ) / N.index -
        (μ {x | ∀ w : W, x w = π w}).toReal| := by
    intro π
    by_cases hb : ∀ x ∈ X, ∃ w : W, x w ≠ π w
    · rw [measure_cylinder_eq_zero hX hb, ENNReal.toReal_zero, sub_zero,
        abs_of_nonneg (by positivity)]
      refine div_le_div_of_nonneg_right ?_ hn.le
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      exact_mod_cast Finset.card_le_card fun v hv => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, s, pat] at hv ⊢
        intro w
        rw [← hv.2]
    · have h0 : s.filter (fun v => pat v = π) = ∅ := by
        refine Finset.filter_eq_empty_iff.mpr fun v hv hvπ => hb fun x hx => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, s] at hv
        obtain ⟨w, hw, hxw⟩ := hv x hx
        refine ⟨⟨w, hw⟩, ?_⟩
        rw [← hvπ]
        exact hxw
      rw [h0, Finset.card_empty, Nat.cast_zero, zero_div]
      exact abs_nonneg _
  have hs : (s.card : ℝ) / N.index ≤ δ := by
    calc (s.card : ℝ) / N.index
        = ∑ π : W → A, ((s.filter fun v => pat v = π).card : ℝ) / N.index := by
          rw [Finset.card_eq_sum_card_fiberwise (f := pat) (t := Finset.univ)
            (fun _ _ => Finset.mem_univ _)]
          push_cast
          rw [Finset.sum_div]
      _ ≤ _ := Finset.sum_le_sum fun π _ => key π
      _ ≤ δ := hφ
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rwa [div_le_iff₀ hn] at hs

theorem soficMeasureEntropy_le_soficTopologicalEntropy [Finite A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {μ : Measure (G → A)} [IsProbabilityMeasure μ]
    {X : Set (G → A)} (hX : μ X = 1) {c : ℕ → Subgroup G} (hc : ∀ j, (c j).FiniteIndex) :
    soficMeasureEntropy μ c ≤ soficTopologicalEntropy X c := by
  unfold soficMeasureEntropy soficTopologicalEntropy
  refine iInf_mono fun W => iInf_mono fun δ => iInf_mono fun _ => ?_
  refine limsup_le_limsup (Eventually.of_forall fun j => ?_)
  have := hc j
  refine EReal.div_le_div_right_of_nonneg (Nat.cast_nonneg' _) (ENNReal.log_monotone ?_)
  exact_mod_cast Nat.card_mono (Set.toFinite _)
    (measureMicrostates_subset_topologicalMicrostates hX (c j) W δ)

omit [Group G] in
theorem measurable_firstCoordinates [MeasurableSpace A] (K : ℕ) :
    Measurable (firstCoordinates (G := G) (A := A) K) :=
  measurable_pi_iff.mpr fun g => measurable_pi_iff.mpr fun i =>
    (measurable_pi_apply (i : ℕ)).comp (measurable_pi_apply g)

theorem coordinateSoficMeasureEntropy_le_coordinateSoficTopologicalEntropy [Finite A]
    [MeasurableSpace A] [MeasurableSingletonClass A] {μ : Measure (G → ℕ → A)}
    [IsProbabilityMeasure μ] {X : Set (G → ℕ → A)} (hX : μ X = 1) {c : ℕ → Subgroup G}
    (hc : ∀ j, (c j).FiniteIndex) :
    coordinateSoficMeasureEntropy μ c ≤ coordinateSoficTopologicalEntropy X c := by
  unfold coordinateSoficMeasureEntropy coordinateSoficTopologicalEntropy
  refine iSup_mono fun K => iInf_mono fun K' => iInf_mono fun h => iInf_mono fun W =>
    iInf_mono fun δ => iInf_mono fun _ => limsup_le_limsup (Eventually.of_forall fun j => ?_)
  have := hc j
  have hm := measurable_firstCoordinates (G := G) (A := A) K'
  have : IsProbabilityMeasure (μ.map (firstCoordinates K')) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hX' : (μ.map (firstCoordinates K')) (firstCoordinates K' '' X) = 1 := by
    refine le_antisymm prob_le_one ?_
    rw [← hX]
    exact (measure_mono (Set.subset_preimage_image _ X)).trans
      (Measure.le_map_apply hm.aemeasurable _)
  refine EReal.div_le_div_right_of_nonneg (Nat.cast_nonneg' _) (ENNReal.log_monotone ?_)
  exact_mod_cast Nat.card_mono (Set.toFinite _)
    (Set.image_mono (measureMicrostates_subset_topologicalMicrostates hX' (c j) W δ))

end B0175
