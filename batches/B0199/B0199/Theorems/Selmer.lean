module

public import B0199.Statements.Main
public import B0199.Realizations.Core
public import B0199.Densities.Counting
public import B0199.Densities.Mass
public import Mathlib.Data.Set.Card.Arithmetic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

noncomputable section

namespace B0199.Cyclic

open B0198.Arithmetic B0198.Twists NumberField Filter Topology

open scoped Classical in
theorem finsum_mem_indicator {α : Type} {s : Set α} (hs : s.Finite) (P : α → Prop) :
    (∑ᶠ x ∈ s, if P x then (1 : ℝ) else 0) = ({x | x ∈ s ∧ P x}.ncard : ℝ) := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hs, Finset.sum_boole]
  have hfin : {x | x ∈ s ∧ P x}.Finite := hs.subset fun x (h : x ∈ s ∧ P x) => h.1
  rw [Set.ncard_eq_toFinset_card _ hfin]
  congr 2
  ext x
  simp

variable {p : ℕ} [Fact p.Prime] {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]

omit [Fact p.Prime] [NumberField F] in
theorem scale_pos (H : ℝ) (hH : 1 < H) : 0 < scale p F L H := by
  unfold scale
  have := Real.log_pos hH
  positivity

theorem tendsto_supportBound : Tendsto (supportBound p F) atTop atTop := by
  have hd : 0 < absoluteDiscriminant F ^ p :=
    pow_pos (one_pos.trans_le one_le_absoluteDiscriminant) p
  have hp1 : (0 : ℝ) < 1 / ((p : ℝ) - 1) := by
    have := sub_one_pos_real (p := p)
    positivity
  exact (tendsto_rpow_atTop hp1).comp (tendsto_id.atTop_div_const hd)

variable [IsAlgClosure F L]

abbrev SelmerSparse (A : CyclicRealization p F L) : Prop :=
  (∀ H, {χ | χ ∈ charSample p L A.badPrimes H ∧ A.selmerTwist χ ≠ ⊥}.Finite) ∧
    Tendsto (fun H => ({χ | χ ∈ charSample p L A.badPrimes H ∧ A.selmerTwist χ ≠ ⊥}.ncard : ℝ) /
      scale p F L H) atTop (𝓝 0)

theorem selmer_bad (hG : Statements.GeneratingClassesOdd) {𝒜 : CyclicRealizationClass}
    (hE : SelmerHypotheses 𝒜) (hp2 : p ≠ 2)
    {A : CyclicRealization p F L} (hA : A ∈ 𝒜 p F L) (hS : A.SelfDualConstituents) :
    SelmerSparse A := by
  obtain ⟨D⟩ := nonempty_decomposition _
    (isSemisimpleUnder_tensorD A.rep (hE.faltings p F L A hA).1)
  have hcore := fun i => part_coreConclusion D i hG hE hp2 hA hS
  let Gen : Fin D.length → ℝ → Set (PChar p F L) := fun i H =>
    {χ | χ ∈ charSample p L A.badPrimes H ∧ IsGeneratingP p L (partRep A D i) (partOp A D i)
      A.badPrimes (partConditions A D i) χ}
  have hfinG : ∀ i H, (Gen i H).Finite := fun i H => ((hcore i).2.1 H).subset fun χ h => h.1
  have hsub : ∀ H, {χ | χ ∈ charSample p L A.badPrimes H ∧ A.selmerTwist χ ≠ ⊥} ⊆
      ⋃ i, Gen i H := by
    intro H χ hχ
    obtain ⟨i, hi⟩ := exists_generating A D χ hχ.2
    exact Set.mem_iUnion.mpr ⟨i, hχ.1, hi⟩
  have hfin : ∀ H, {χ | χ ∈ charSample p L A.badPrimes H ∧ A.selmerTwist χ ≠ ⊥}.Finite :=
    fun H => (Set.finite_iUnion fun i => hfinG i H).subset (hsub H)
  refine ⟨hfin, ?_⟩
  have hGen : ∀ i, Tendsto (fun H => ((Gen i H).ncard : ℝ) / scale p F L H) atTop (𝓝 0) := by
    intro i
    have h := (hcore i).2.2.1 0
    simp only [pow_zero] at h
    refine h.congr fun H => ?_
    rw [finsum_mem_indicator ((hcore i).2.1 H)]
  have hsum : Tendsto (fun H => ∑ i, ((Gen i H).ncard : ℝ) / scale p F L H) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun i _ => hGen i
  refine squeeze_zero' ((eventually_gt_atTop 1).mono fun H hH =>
    div_nonneg (Nat.cast_nonneg _) (scale_pos H hH).le) ?_ hsum
  filter_upwards [eventually_gt_atTop 1] with H hH
  rw [← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (scale_pos H hH).le
  calc ({χ | χ ∈ charSample p L A.badPrimes H ∧ A.selmerTwist χ ≠ ⊥}.ncard : ℝ)
      ≤ ((⋃ i, Gen i H).ncard : ℝ) := by
        exact_mod_cast Set.ncard_le_ncard (hsub H) (Set.finite_iUnion fun i => hfinG i H)
    _ ≤ ∑ i, ((Gen i H).ncard : ℝ) := by
        exact_mod_cast Set.ncard_iUnion_le_of_fintype _

theorem ratio_le_of_lower {n N s c : ℝ} (hn : 0 ≤ n) (hc : 0 < c) (hs : 0 < s)
    (hN : c * s ≤ N) : n / N ≤ c⁻¹ * (n / s) := by
  calc n / N ≤ n / (c * s) := div_le_div_of_nonneg_left hn (mul_pos hc hs) hN
    _ = c⁻¹ * (n / s) := by field_simp

end B0199.Cyclic

namespace B0199.Cyclic

open B0198.Arithmetic B0198.Twists NumberField Filter Topology

theorem rationalSelmerVanishing_of_sparse {p : ℕ} [Fact p.Prime] {F L : Type} [Field F]
    [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L] {𝒜 : CyclicRealizationClass}
    (hE : SelmerHypotheses 𝒜) {A : CyclicRealization p F L}
    (hbad : SelmerSparse A) :
    (∀ U, PositiveLowerDensityP p L (charSample p L A.badPrimes) U →
      Tendsto (massIn p L (charSample p L A.badPrimes) U fun χ => A.selmerTwist χ = ⊥)
        atTop (𝓝 1)) ∧
    ∀ U, PositiveLowerDensityP p L (discSample p L) U →
      Tendsto (massIn p L (discSample p L) U fun χ => A.selmerTwist χ = ⊥) atTop (𝓝 1) := by
  obtain ⟨hfin, hlim⟩ := hbad
  refine ⟨fun U hU => tendsto_massIn_one _ U _ hU ?_, fun U hU => tendsto_massIn_one _ U _ hU ?_⟩
  · obtain ⟨c, hc, hev⟩ := eventually_scale_le_charSample p F L hE.cyclicFieldCount A.badPrimes
    have hlim' := hlim.const_mul c⁻¹
    rw [mul_zero] at hlim'
    refine squeeze_zero' (Eventually.of_forall fun H =>
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_ hlim'
    filter_upwards [hev, eventually_gt_atTop 1] with H hH hH1
    by_cases hf : (charSample p L A.badPrimes H).Finite
    · exact ratio_le_of_lower (Nat.cast_nonneg _) hc (scale_pos H hH1) (hH hf)
    · rw [Set.Infinite.ncard hf, Nat.cast_zero, div_zero]
      exact mul_nonneg (inv_nonneg.mpr hc.le) (div_nonneg (Nat.cast_nonneg _)
        (scale_pos H hH1).le)
  · obtain ⟨c, hc, hev⟩ := eventually_scale_le_cyclicFields p F L hE.cyclicFieldCount
    have hlim' := (hlim.comp (tendsto_supportBound (p := p) (F := F))).const_mul c⁻¹
    rw [mul_zero] at hlim'
    refine squeeze_zero' (Eventually.of_forall fun X =>
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_ hlim'
    filter_upwards [hev, (tendsto_supportBound (p := p) (F := F)).eventually
      (eventually_gt_atTop 1)] with X hX hX1
    simp only [Function.comp_apply]
    by_cases hf : (discSample (F := F) p L X).Finite
    · have hN : c * scale p F L (supportBound p F X) ≤ ((discSample (F := F) p L X).ncard : ℝ) :=
        hX.trans (by exact_mod_cast ncard_cyclicFields_le subset_rfl hf)
      have hsub : {χ | χ ∈ discSample (F := F) p L X ∧ ¬ A.selmerTwist χ = ⊥} ⊆
          {χ | χ ∈ charSample p L A.badPrimes (supportBound p F X) ∧ A.selmerTwist χ ≠ ⊥} :=
        fun χ h => ⟨discSample_subset A.badPrimes X h.1, h.2⟩
      have hn : ({χ | χ ∈ discSample (F := F) p L X ∧ ¬ A.selmerTwist χ = ⊥}.ncard : ℝ) ≤
          ({χ | χ ∈ charSample p L A.badPrimes (supportBound p F X) ∧
            A.selmerTwist χ ≠ ⊥}.ncard : ℝ) := by
        exact_mod_cast Set.ncard_le_ncard hsub (hfin _)
      refine (ratio_le_of_lower (Nat.cast_nonneg _) hc (scale_pos _ hX1) hN).trans ?_
      refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hn (scale_pos _ hX1).le)
        (inv_nonneg.mpr hc.le)
    · rw [Set.Infinite.ncard hf, Nat.cast_zero, div_zero]
      exact mul_nonneg (inv_nonneg.mpr hc.le) (div_nonneg (Nat.cast_nonneg _)
        (scale_pos _ hX1).le)

end B0199.Cyclic
