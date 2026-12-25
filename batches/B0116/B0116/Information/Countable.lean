module

public import B0116.Statements.Main
public import B0116.Information.Conditional
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

namespace B0116

open MeasureTheory Finset Real Filter Topology

noncomputable section

theorem negMulLog_le_tsum {ι : Type*} {x : ι → ℝ} (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1)
    {S : ℝ} (hS : HasSum x S) (hη : Summable fun i => negMulLog (x i)) :
    negMulLog S ≤ ∑' i, negMulLog (x i) := by
  have hc := (continuous_negMulLog.tendsto S).comp hS
  refine le_of_tendsto' hc fun s => ?_
  calc negMulLog (∑ i ∈ s, x i) ≤ ∑ i ∈ s, negMulLog (x i) :=
        B0039.negMulLog_sum_le s fun i _ => hx0 i
    _ ≤ ∑' i, negMulLog (x i) := hη.sum_le_tsum s fun i _ => negMulLog_nonneg (hx0 i) (hx1 i)

theorem negMulLog_indicator {X : Type*} (s : Set X) (m : X → ℝ) (x : X) :
    negMulLog (s.indicator m x) = s.indicator (fun x => negMulLog (m x)) x := by
  by_cases hx : x ∈ s
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, negMulLog_zero]

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

section Atoms

variable {X : Type*} [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X]

theorem hasSum_measureReal_preimage {V : Ω → X} (hV : Measurable V) (s : Set X) :
    HasSum (fun x => s.indicator (fun x => μ.real (V ⁻¹' {x})) x) (μ.real (V ⁻¹' s)) := by
  have hdisj : Pairwise (Function.onFun Disjoint fun x : X => V ⁻¹' ({x} ∩ s)) := by
    intro i j hij
    refine Set.disjoint_left.2 fun ω hi hj => hij ?_
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_singleton_iff] at hi hj
    rw [← hi.1, ← hj.1]
  have hmeas : ∀ x : X, MeasurableSet (V ⁻¹' ({x} ∩ s)) := fun x =>
    hV ((measurableSet_singleton x).inter (Set.to_countable s).measurableSet)
  have hU : (⋃ x : X, V ⁻¹' ({x} ∩ s)) = V ⁻¹' s := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_inter_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, h2⟩ => h2, fun h => ⟨V ω, rfl, h⟩⟩
  have h := measure_iUnion (μ := μ) hdisj hmeas
  rw [hU] at h
  have hsum : ∑' x, μ (V ⁻¹' ({x} ∩ s)) ≠ ⊤ := by
    rw [← h]
    exact measure_ne_top μ _
  have h2 := ENNReal.hasSum_toReal hsum
  rw [← ENNReal.tsum_toReal_eq fun x => measure_ne_top μ _, ← h] at h2
  have e : (fun x => s.indicator (fun x => μ.real (V ⁻¹' {x})) x) =
      fun x => (μ (V ⁻¹' ({x} ∩ s))).toReal := by
    funext x
    by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem hx, measureReal_def]
      congr 3
      ext y
      simp only [Set.mem_singleton_iff, Set.mem_inter_iff]
      exact ⟨fun h => ⟨h, h ▸ hx⟩, fun h => h.1⟩
    · rw [Set.indicator_of_notMem hx]
      have he : V ⁻¹' ({x} ∩ s) = ∅ := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro h
        rw [h]
        exact hx
      rw [he, measure_empty, ENNReal.toReal_zero]
  rw [e, measureReal_def]
  exact h2

theorem hasSum_measureReal_atom {V : Ω → X} (hV : Measurable V) :
    HasSum (fun x => μ.real (V ⁻¹' {x})) 1 := by
  have h := hasSum_measureReal_preimage μ hV Set.univ
  simpa only [Set.indicator_univ, Set.preimage_univ, probReal_univ] using h

theorem sum_negMulLog_comp_le {Y : Type*} (c : X → Y) (F : Finset Y) (hF : ∀ x, c x ∈ F)
    {V : Ω → X} (hV : Measurable V) (hη : Summable fun x => negMulLog (μ.real (V ⁻¹' {x}))) :
    ∑ y ∈ F, negMulLog (μ.real ((c ∘ V) ⁻¹' {y})) ≤ ∑' x, negMulLog (μ.real (V ⁻¹' {x})) := by
  set g : X → ℝ := fun x => negMulLog (μ.real (V ⁻¹' {x})) with hg
  have hpiece : ∀ y, negMulLog (μ.real ((c ∘ V) ⁻¹' {y})) ≤
      ∑' x, (c ⁻¹' {y}).indicator g x := by
    intro y
    have hS := hasSum_measureReal_preimage μ hV (c ⁻¹' {y})
    rw [← Set.preimage_comp] at hS
    have hle : ∀ x, (c ⁻¹' {y}).indicator (fun x => μ.real (V ⁻¹' {x})) x ≤ 1 := by
      intro x
      by_cases hx : x ∈ c ⁻¹' {y}
      · rw [Set.indicator_of_mem hx]
        exact measureReal_le_one
      · rw [Set.indicator_of_notMem hx]
        exact zero_le_one
    have hsm : Summable fun x =>
        negMulLog ((c ⁻¹' {y}).indicator (fun x => μ.real (V ⁻¹' {x})) x) :=
      (hη.indicator (c ⁻¹' {y})).congr fun x => (negMulLog_indicator _ _ x).symm
    have h := negMulLog_le_tsum (fun x => Set.indicator_nonneg (fun x _ => measureReal_nonneg) x)
      hle hS hsm
    refine h.trans (le_of_eq (tsum_congr fun x => ?_))
    exact negMulLog_indicator _ _ x
  calc ∑ y ∈ F, negMulLog (μ.real ((c ∘ V) ⁻¹' {y}))
      ≤ ∑ y ∈ F, ∑' x, (c ⁻¹' {y}).indicator g x := sum_le_sum fun y _ => hpiece y
    _ = ∑' x, ∑ y ∈ F, (c ⁻¹' {y}).indicator g x :=
        (Summable.tsum_finsetSum fun y _ => hη.indicator _).symm
    _ = ∑' x, g x := by
        refine tsum_congr fun x => ?_
        rw [sum_eq_single (c x)]
        · exact Set.indicator_of_mem (by simp) g
        · intro y _ hy
          exact Set.indicator_of_notMem (by simpa using Ne.symm hy) g
        · intro h
          exact absurd (hF x) h

end Atoms

section Nat

variable {p q : Ω → ℕ}

omit [IsProbabilityMeasure μ] in
theorem entropy_eq_tsum (p : Ω → ℕ) :
    entropy μ p = (∑' k, negMulLog (μ.real (p ⁻¹' {k}))) / Real.log 2 :=
  tsum_div_const

omit [MeasurableSpace Ω] in
theorem preimage_min_eq_empty (p : Ω → ℕ) {n k : ℕ} (hk : n < k) :
    (fun ω => min (p ω) n) ⁻¹' {k} = ∅ := by
  ext ω
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
  omega

omit [MeasurableSpace Ω] in
theorem preimage_min_eq (p : Ω → ℕ) {n k : ℕ} (hk : k < n) :
    (fun ω => min (p ω) n) ⁻¹' {k} = p ⁻¹' {k} := by
  ext ω
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  omega

omit [IsProbabilityMeasure μ] in
theorem entropy_min_eq_sum (p : Ω → ℕ) (n : ℕ) :
    entropy μ (fun ω => min (p ω) n) =
      (∑ k ∈ range (n + 1), negMulLog (μ.real ((fun ω => min (p ω) n) ⁻¹' {k}))) /
        Real.log 2 := by
  rw [entropy_eq_tsum, tsum_eq_sum]
  intro k hk
  rw [mem_range, not_lt] at hk
  rw [preimage_min_eq_empty p (by omega), measureReal_empty, negMulLog_zero]

omit [IsProbabilityMeasure μ] in
theorem finiteEntropy_min (p : Ω → ℕ) (n : ℕ) : FiniteEntropy μ fun ω => min (p ω) n := by
  refine summable_of_ne_finset_zero (s := range (n + 1)) fun k hk => ?_
  rw [mem_range, not_lt] at hk
  rw [preimage_min_eq_empty p (by omega), measureReal_empty, negMulLog_zero]

theorem entropy_min_le (hp : Measurable p) (hfin : FiniteEntropy μ p) (n : ℕ) :
    entropy μ (fun ω => min (p ω) n) ≤ entropy μ p := by
  rw [entropy_min_eq_sum, entropy_eq_tsum]
  refine div_le_div_of_nonneg_right ?_ (Real.log_pos one_lt_two).le
  exact sum_negMulLog_comp_le μ (fun a => min a n) (range (n + 1))
    (fun a => by simp only [mem_range]; omega) hp hfin

theorem sum_range_le_entropy_min (p : Ω → ℕ) (n : ℕ) :
    (∑ k ∈ range n, negMulLog (μ.real (p ⁻¹' {k}))) / Real.log 2 ≤
      entropy μ (fun ω => min (p ω) n) := by
  rw [entropy_min_eq_sum, sum_range_succ]
  refine div_le_div_of_nonneg_right ?_ (Real.log_pos one_lt_two).le
  have h := negMulLog_nonneg (measureReal_nonneg (μ := μ)
    (s := (fun ω => min (p ω) n) ⁻¹' {n})) measureReal_le_one
  have e : ∑ k ∈ range n, negMulLog (μ.real ((fun ω => min (p ω) n) ⁻¹' {k})) =
      ∑ k ∈ range n, negMulLog (μ.real (p ⁻¹' {k})) :=
    sum_congr rfl fun k hk => by rw [preimage_min_eq p (mem_range.1 hk)]
  linarith

theorem tendsto_entropy_min (hp : Measurable p) (hfin : FiniteEntropy μ p) :
    Tendsto (fun n => entropy μ fun ω => min (p ω) n) atTop (𝓝 (entropy μ p)) := by
  have hlow : Tendsto (fun n => (∑ k ∈ range n, negMulLog (μ.real (p ⁻¹' {k}))) / Real.log 2)
      atTop (𝓝 (entropy μ p)) := by
    rw [entropy_eq_tsum]
    exact hfin.hasSum.tendsto_sum_nat.div_const _
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
    (fun n => sum_range_le_entropy_min μ p n) fun n => entropy_min_le μ hp hfin n

end Nat

end

end B0116
