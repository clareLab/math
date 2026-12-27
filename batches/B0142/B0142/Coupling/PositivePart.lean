module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Order.UpperLower.Basic

@[expose] public section

namespace B0142

open MeasureTheory Real Set
open scoped ENNReal

theorem lintegral_ofReal_add_sub {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P]
    {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y) (k : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (X ω + Y ω - k) ∂P = ∫⁻ s, P {ω | s < X ω ∧ k - s < Y ω} := by
  have h1 : ∀ ω, ENNReal.ofReal (X ω + Y ω - k) =
      ∫⁻ s, (Ioo (k - Y ω) (X ω)).indicator 1 s := by
    intro ω
    rw [lintegral_indicator_one measurableSet_Ioo, Real.volume_Ioo]
    congr 1
    ring
  simp_rw [h1]
  have hset : MeasurableSet {p : Ω × ℝ | k - Y p.1 < p.2 ∧ p.2 < X p.1} :=
    (measurableSet_lt (measurable_const.sub (hY.comp measurable_fst)) measurable_snd).inter
      (measurableSet_lt measurable_snd (hX.comp measurable_fst))
  have hfun : Function.uncurry (fun ω s ↦ (Ioo (k - Y ω) (X ω)).indicator (1 : ℝ → ℝ≥0∞) s) =
      {p : Ω × ℝ | k - Y p.1 < p.2 ∧ p.2 < X p.1}.indicator 1 := by
    ext ⟨ω, s⟩
    simp only [Function.uncurry_apply_pair, indicator_apply, mem_Ioo, mem_ofPred_eq, Pi.one_apply]
  rw [lintegral_lintegral_swap (by rw [hfun]; exact (measurable_one.indicator hset).aemeasurable)]
  congr 1
  ext s
  have hs : MeasurableSet {ω | s < X ω ∧ k - s < Y ω} :=
    (measurableSet_lt measurable_const hX).inter (measurableSet_lt measurable_const hY)
  rw [← lintegral_indicator_one hs]
  congr 1
  ext ω
  simp only [indicator_apply, mem_Ioo, mem_ofPred_eq, Pi.one_apply]
  congr 1
  apply propext
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h2, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, h1⟩

theorem union_eq_univ_or_inter_eq_empty {U V : Set ℝ} (hU : IsUpperSet U) (hV : IsLowerSet V) :
    U ∪ V = univ ∨ U ∩ V = ∅ := by
  by_contra h
  push Not at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨x, hx⟩ := (ne_univ_iff_exists_notMem _).1 h1
  obtain ⟨z, hzU, hzV⟩ := h2
  rw [mem_union, not_or] at hx
  rcases le_total z x with h | h
  · exact hx.1 (hU h hzU)
  · exact hx.2 (hV h hzV)

theorem measure_inter_eq_of_isUpperSet_of_isLowerSet {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {U V : Set ℝ} (hU : IsUpperSet U) (hV : IsLowerSet V) (hVm : MeasurableSet V) :
    μ (U ∩ V) = μ U + μ V - 1 := by
  have h := measure_union_add_inter (μ := μ) U hVm
  rcases union_eq_univ_or_inter_eq_empty hU hV with h1 | h1
  · rw [h1, measure_univ, add_comm] at h
    exact ENNReal.eq_sub_of_add_eq ENNReal.one_ne_top h
  · rw [h1, measure_empty, add_zero] at h
    rw [h1, measure_empty, ← h]
    exact (tsub_eq_zero_of_le prob_le_one).symm

theorem measure_inter_eq_min_of_isUpperSet {μ : Measure ℝ} {U V : Set ℝ} (hU : IsUpperSet U)
    (hV : IsUpperSet V) : μ (U ∩ V) = min (μ U) (μ V) := by
  rcases hU.total hV with h | h
  · rw [inter_eq_left.2 h, min_eq_left (measure_mono h)]
  · rw [inter_eq_right.2 h, min_eq_right (measure_mono h)]

theorem measure_inter_eq_min_of_isLowerSet {μ : Measure ℝ} {U V : Set ℝ} (hU : IsLowerSet U)
    (hV : IsLowerSet V) : μ (U ∩ V) = min (μ U) (μ V) := by
  rcases hU.total hV with h | h
  · rw [inter_eq_left.2 h, min_eq_left (measure_mono h)]
  · rw [inter_eq_right.2 h, min_eq_right (measure_mono h)]

theorem measure_add_measure_sub_one_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Set Ω} (hY : MeasurableSet Y) : P X + P Y - 1 ≤ P (X ∩ Y) := by
  have h := measure_union_add_inter (μ := P) X hY
  rw [tsub_le_iff_right, ← h, add_comm (P (X ∪ Y))]
  gcongr
  exact prob_le_one

theorem measure_gt_eq_of_map_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure ℝ}
    {A : Ω → ℝ} {f : ℝ → ℝ} (hA : Measurable A) (hf : Measurable f) (h : μ.map f = P.map A)
    (s : ℝ) : μ {z | s < f z} = P {ω | s < A ω} := by
  have := congrArg (fun ν : Measure ℝ ↦ ν (Ioi s)) h
  simp only [Measure.map_apply hf measurableSet_Ioi, Measure.map_apply hA measurableSet_Ioi]
    at this
  exact this

theorem lintegral_posPart_countermonotone_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ] {A B : Ω → ℝ}
    (hA : Measurable A) (hB : Measurable B) {f g : ℝ → ℝ} (hf : Monotone f) (hg : Antitone g)
    (hfA : μ.map f = P.map A) (hgB : μ.map g = P.map B) (k : ℝ) :
    ∫⁻ z, ENNReal.ofReal (f z + g z - k) ∂μ ≤ ∫⁻ ω, ENNReal.ofReal (A ω + B ω - k) ∂P := by
  rw [lintegral_ofReal_add_sub μ hf.measurable hg.measurable,
    lintegral_ofReal_add_sub P hA hB]
  refine lintegral_mono fun s ↦ ?_
  have hU : IsUpperSet {z | s < f z} := fun a b hab ha ↦ lt_of_lt_of_le ha (hf hab)
  have hV : IsLowerSet {z | k - s < g z} := fun a b hab ha ↦ lt_of_lt_of_le ha (hg hab)
  have hVm : MeasurableSet {z | k - s < g z} := measurableSet_lt measurable_const hg.measurable
  have h1 := measure_inter_eq_of_isUpperSet_of_isLowerSet (μ := μ) hU hV hVm
  have h2 : {z | s < f z ∧ k - s < g z} = {z | s < f z} ∩ {z | k - s < g z} := rfl
  have h3 : {ω | s < A ω ∧ k - s < B ω} = {ω | s < A ω} ∩ {ω | k - s < B ω} := rfl
  rw [h2, h3, h1, measure_gt_eq_of_map_eq hA hf.measurable hfA,
    measure_gt_eq_of_map_eq hB hg.measurable hgB]
  exact measure_add_measure_sub_one_le (measurableSet_lt measurable_const hB)

theorem le_lintegral_posPart_comonotone {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ] {A B : Ω → ℝ}
    (hA : Measurable A) (hB : Measurable B) {f g : ℝ → ℝ}
    (hfg : (Monotone f ∧ Monotone g) ∨ (Antitone f ∧ Antitone g))
    (hfA : μ.map f = P.map A) (hgB : μ.map g = P.map B) (k : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (A ω + B ω - k) ∂P ≤ ∫⁻ z, ENNReal.ofReal (f z + g z - k) ∂μ := by
  have hfm : Measurable f := by
    rcases hfg with h | h
    · exact h.1.measurable
    · exact h.1.measurable
  have hgm : Measurable g := by
    rcases hfg with h | h
    · exact h.2.measurable
    · exact h.2.measurable
  rw [lintegral_ofReal_add_sub μ hfm hgm, lintegral_ofReal_add_sub P hA hB]
  refine lintegral_mono fun s ↦ ?_
  have h2 : {z | s < f z ∧ k - s < g z} = {z | s < f z} ∩ {z | k - s < g z} := rfl
  have h3 : {ω | s < A ω ∧ k - s < B ω} = {ω | s < A ω} ∩ {ω | k - s < B ω} := rfl
  have hmin : μ ({z | s < f z} ∩ {z | k - s < g z}) =
      min (μ {z | s < f z}) (μ {z | k - s < g z}) := by
    rcases hfg with h | h
    · exact measure_inter_eq_min_of_isUpperSet (fun a b hab ha ↦ lt_of_lt_of_le ha (h.1 hab))
        (fun a b hab ha ↦ lt_of_lt_of_le ha (h.2 hab))
    · exact measure_inter_eq_min_of_isLowerSet (fun a b hab ha ↦ lt_of_lt_of_le ha (h.1 hab))
        (fun a b hab ha ↦ lt_of_lt_of_le ha (h.2 hab))
  rw [h2, h3, hmin, measure_gt_eq_of_map_eq hA hfm hfA, measure_gt_eq_of_map_eq hB hgm hgB]
  exact le_min (measure_mono inter_subset_left) (measure_mono inter_subset_right)

theorem ofReal_abs_eq_add (w : ℝ) :
    ENNReal.ofReal |w| = ENNReal.ofReal w + ENNReal.ofReal (-w) := by
  rcases le_total w 0 with h | h
  · rw [abs_of_nonpos h, ENNReal.ofReal_of_nonpos h, zero_add]
  · rw [abs_of_nonneg h, ENNReal.ofReal_of_nonpos (neg_nonpos.2 h), add_zero]

theorem map_neg_eq {α : Type*} [MeasurableSpace α] {ν : Measure α} {F : α → ℝ}
    (hF : Measurable F) : ν.map (fun x ↦ -F x) = (ν.map F).map (fun x ↦ -x) := by
  rw [Measure.map_map measurable_neg hF]
  rfl

theorem lintegral_abs_countermonotone_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ] {A B : Ω → ℝ}
    (hA : Measurable A) (hB : Measurable B) {f g : ℝ → ℝ} (hf : Monotone f) (hg : Antitone g)
    (hfA : μ.map f = P.map A) (hgB : μ.map g = P.map B) (c : ℝ) :
    ∫⁻ z, ENNReal.ofReal |f z + g z - c| ∂μ ≤ ∫⁻ ω, ENNReal.ofReal |A ω + B ω - c| ∂P := by
  have hfA' : μ.map (fun z ↦ -f z) = P.map (fun ω ↦ -A ω) := by
    rw [map_neg_eq hf.measurable, hfA, ← map_neg_eq hA]
  have hgB' : μ.map (fun z ↦ -g z) = P.map (fun ω ↦ -B ω) := by
    rw [map_neg_eq hg.measurable, hgB, ← map_neg_eq hB]
  have h1 := lintegral_posPart_countermonotone_le hA hB hf hg hfA hgB c
  have h2 := lintegral_posPart_countermonotone_le hB.neg hA.neg (fun a b h ↦ neg_le_neg (hg h))
    (fun a b h ↦ neg_le_neg (hf h)) hgB' hfA' (-c)
  have e1 : ∀ z, ENNReal.ofReal |f z + g z - c| =
      ENNReal.ofReal (f z + g z - c) + ENNReal.ofReal (-g z + -f z - -c) := by
    intro z
    rw [ofReal_abs_eq_add]
    congr 2
    ring
  have e2 : ∀ ω, ENNReal.ofReal |A ω + B ω - c| =
      ENNReal.ofReal (A ω + B ω - c) + ENNReal.ofReal (-B ω + -A ω - -c) := by
    intro ω
    rw [ofReal_abs_eq_add]
    congr 2
    ring
  simp_rw [e1, e2]
  have hfm := hf.measurable
  have hgm := hg.measurable
  rw [lintegral_add_left
    (Measurable.ennreal_ofReal (by fun_prop : Measurable fun z ↦ f z + g z - c)),
    lintegral_add_left (Measurable.ennreal_ofReal (by fun_prop : Measurable fun ω ↦ A ω + B ω - c))]
  exact add_le_add h1 h2

end B0142
