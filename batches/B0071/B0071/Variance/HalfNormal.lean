module

public import B0071.CrossPolytope.Moments
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

namespace B0071

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal

theorem sq_integral_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {u v : α → ℝ}
    (hu : Integrable (fun x ↦ u x ^ 2) μ) (hv : Integrable (fun x ↦ v x ^ 2) μ)
    (huv : Integrable (fun x ↦ u x * v x) μ) :
    (∫ x, u x * v x ∂μ) ^ 2 ≤ (∫ x, u x ^ 2 ∂μ) * ∫ x, v x ^ 2 ∂μ := by
  set A := ∫ x, u x ^ 2 ∂μ
  set B := ∫ x, u x * v x ∂μ
  set C := ∫ x, v x ^ 2 ∂μ
  have hq : ∀ l : ℝ, 0 ≤ A - 2 * l * B + l ^ 2 * C := by
    intro l
    have e : ∀ x, (u x - l * v x) ^ 2 = u x ^ 2 - 2 * l * (u x * v x) + l ^ 2 * v x ^ 2 :=
      fun x ↦ by ring
    have h : ∫ x, (u x - l * v x) ^ 2 ∂μ = A - 2 * l * B + l ^ 2 * C := by
      simp_rw [e]
      have i1 : Integrable (fun x ↦ u x ^ 2 - 2 * l * (u x * v x)) μ := hu.sub (huv.const_mul _)
      have i2 : Integrable (fun x ↦ l ^ 2 * v x ^ 2) μ := hv.const_mul _
      have i3 : Integrable (fun x ↦ 2 * l * (u x * v x)) μ := huv.const_mul _
      rw [integral_add i1 i2, integral_sub hu i3, integral_const_mul, integral_const_mul]
    rw [← h]
    exact integral_nonneg fun x ↦ sq_nonneg _
  have hC : 0 ≤ C := integral_nonneg fun x ↦ sq_nonneg _
  rcases hC.eq_or_lt with hC0 | hC0
  · have hB : B = 0 := by
      by_contra hB
      have h1 := hq ((A + 1) / (2 * B))
      have h2 : 2 * ((A + 1) / (2 * B)) * B = A + 1 := by field_simp
      rw [← hC0, mul_zero, add_zero, h2] at h1
      linarith
    rw [hB, ← hC0]
    simp
  · have h1 := hq (B / C)
    have e : A - 2 * (B / C) * B + (B / C) ^ 2 * C = A - B ^ 2 / C := by
      field_simp
      ring
    rw [e, sub_nonneg, div_le_iff₀ hC0] at h1
    linarith

theorem integrable_of_abs_le_gaussianReal {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (gaussianReal 0 1)) (C : ℝ) (j : ℕ)
    (hC : ∀ t, |f t| ≤ C * (1 + t ^ 2) ^ j) : Integrable f (gaussianReal 0 1) := by
  have h := measurePreserving_eval_gaussianPi (0 : Fin 1)
  rw [← h.map_eq] at hf ⊢
  refine (integrable_map_measure hf h.measurable.aemeasurable).2 ?_
  refine integrable_of_abs_le (hf.comp_measurable h.measurable) C j fun x ↦ ?_
  simpa using hC (x 0)

theorem integral_prod_sub_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Integrable f μ)
    (hf2 : Integrable (fun x ↦ f x ^ 2) μ) :
    ∫ p, (f p.1 - f p.2) ^ 2 ∂μ.prod μ = 2 * (∫ x, f x ^ 2 ∂μ - (∫ x, f x ∂μ) ^ 2) := by
  have h1 : Integrable (fun p : α × α ↦ f p.1 ^ 2 * 1) (μ.prod μ) :=
    hf2.mul_prod (integrable_const 1)
  have h2 : Integrable (fun p : α × α ↦ 1 * f p.2 ^ 2) (μ.prod μ) :=
    (integrable_const 1).mul_prod hf2
  have h3 : Integrable (fun p : α × α ↦ f p.1 * f p.2) (μ.prod μ) := hf.mul_prod hf
  have e : ∀ p : α × α, (f p.1 - f p.2) ^ 2 =
      f p.1 ^ 2 * 1 - 2 * (f p.1 * f p.2) + 1 * f p.2 ^ 2 := fun p ↦ by ring
  simp_rw [e]
  have i1 : Integrable (fun p : α × α ↦ f p.1 ^ 2 * 1 - 2 * (f p.1 * f p.2)) (μ.prod μ) :=
    h1.sub (h3.const_mul 2)
  have i3 : Integrable (fun p : α × α ↦ 2 * (f p.1 * f p.2)) (μ.prod μ) := h3.const_mul 2
  rw [integral_add i1 h2, integral_sub h1 i3, integral_const_mul, integral_prod_mul,
    integral_prod_mul (fun x ↦ f x ^ 2) (fun _ ↦ (1 : ℝ)),
    integral_prod_mul (fun _ ↦ (1 : ℝ)) (fun x ↦ f x ^ 2)]
  simp
  ring

theorem integral_indicator_abs_ge {F : ℝ → ℝ} (hF : Integrable (fun x ↦ F x * phi x))
    (heven : ∀ x, F (-x) = F x) {s : ℝ} (hs : 0 < s) :
    ∫ x, {x : ℝ | s ≤ |x|}.indicator F x ∂gaussianReal 0 1 = 2 * ∫ x in Ioi s, F x * phi x := by
  have hm : MeasurableSet {x : ℝ | s ≤ |x|} := measurableSet_le measurable_const (by fun_prop)
  rw [integral_gaussianReal_eq]
  have e : ∀ x, phi x • {x : ℝ | s ≤ |x|}.indicator F x =
      {x : ℝ | s ≤ |x|}.indicator (fun x ↦ F x * phi x) x := fun x ↦ by
    by_cases hx : x ∈ {x : ℝ | s ≤ |x|}
    · rw [indicator_of_mem hx, indicator_of_mem hx, smul_eq_mul, mul_comm]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, smul_zero]
  simp_rw [e]
  rw [integral_even (hF.indicator hm) (fun x ↦ by simp [indicator_apply, abs_neg, heven, phi_neg])]
  congr 1
  rw [setIntegral_congr_fun measurableSet_Ioi (g := (Ici s).indicator (fun x ↦ F x * phi x))
    (fun x hx ↦ by
      simp only [indicator_apply, mem_ofPred_eq, mem_Ici, abs_of_pos (mem_Ioi.1 hx)]),
    setIntegral_indicator measurableSet_Ici,
    inter_eq_right.2 (fun x hx ↦ mem_Ioi.2 (lt_of_lt_of_le hs hx)), integral_Ici_eq_integral_Ioi]

theorem integral_indicator_abs_lt {F : ℝ → ℝ} (hF : Integrable F (gaussianReal 0 1)) {s : ℝ} :
    ∫ x, {x : ℝ | |x| < s}.indicator F x ∂gaussianReal 0 1 =
      ∫ x, F x ∂gaussianReal 0 1 - ∫ x, {x : ℝ | s ≤ |x|}.indicator F x ∂gaussianReal 0 1 := by
  have hm : MeasurableSet {x : ℝ | s ≤ |x|} := measurableSet_le measurable_const (by fun_prop)
  have hc : {x : ℝ | |x| < s} = {x : ℝ | s ≤ |x|}ᶜ := by
    ext x
    simp
  rw [hc, integral_indicator hm.compl, integral_indicator hm]
  linarith [integral_add_compl hm hF]

theorem integral_mul_indicator_layerWeight {s : ℝ} (hs : 0 < s) :
    ∫ p : ℝ × ℝ, {p : ℝ × ℝ | |p.2| < s ∧ s ≤ |p.1|}.indicator (fun p ↦ p.1 ^ 2 - p.2 ^ 2) p
      ∂(gaussianReal 0 1).prod (gaussianReal 0 1) = 2 * (s * phi s) := by
  have hm1 : MeasurableSet {x : ℝ | s ≤ |x|} := measurableSet_le measurable_const (by fun_prop)
  have hm2 : MeasurableSet {x : ℝ | |x| < s} := measurableSet_lt (by fun_prop) measurable_const
  have hx2 : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)).integrable_sq
  have hI1 := integral_indicator_abs_ge (F := fun x ↦ x ^ 2) (integrable_pow_mul_phi 2)
    (fun x ↦ by ring) hs
  have hI2 := integral_indicator_abs_ge (F := fun _ ↦ (1 : ℝ)) (by simpa using integrable_phi)
    (fun _ ↦ rfl) hs
  have e : ∀ p : ℝ × ℝ, {p : ℝ × ℝ | |p.2| < s ∧ s ≤ |p.1|}.indicator (fun p ↦ p.1 ^ 2 - p.2 ^ 2) p
      = {x : ℝ | s ≤ |x|}.indicator (fun x ↦ x ^ 2) p.1 *
          {x : ℝ | |x| < s}.indicator (fun _ ↦ (1 : ℝ)) p.2 -
        {x : ℝ | s ≤ |x|}.indicator (fun _ ↦ (1 : ℝ)) p.1 *
          {x : ℝ | |x| < s}.indicator (fun x ↦ x ^ 2) p.2 := by
    intro p
    by_cases h1 : s ≤ |p.1| <;> by_cases h2 : |p.2| < s <;>
      simp [h1, h2]
  simp_rw [e]
  rw [integral_sub ((hx2.indicator hm1).mul_prod ((integrable_const 1).indicator hm2))
    (((integrable_const 1).indicator hm1).mul_prod (hx2.indicator hm2)),
    integral_prod_mul, integral_prod_mul, integral_indicator_abs_lt hx2,
    integral_indicator_abs_lt (integrable_const 1)]
  beta_reduce at hI1 hI2
  rw [hI1, hI2, integral_const, integral_sq_gaussianReal, integral_Ioi_sq_mul_phi]
  simp only [probReal_univ, smul_eq_mul, mul_one, one_mul, normalTail]
  ring

theorem sq_setIntegral_Ioc_le {g : ℝ → ℝ} (hg : Measurable g) {K : ℝ} {a b : ℝ}
    (hgK : ∀ t ∈ Ioc a b, |g t| ≤ K) (ha : 0 < a) (hab : a ≤ b) :
    (∫ s in Ioc a b, g s) ^ 2 ≤ (∫ s in Ioc a b, g s ^ 2 / s) * ((b ^ 2 - a ^ 2) / 2) := by
  have hmem := ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := a) (b := b))
  have hu : Integrable (fun s ↦ (g s / √s) ^ 2) (volume.restrict (Ioc a b)) := by
    refine (integrable_const (K ^ 2 / a)).mono'
      ((hg.div Real.continuous_sqrt.measurable).pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hmem] with s hs
    have hs0 : 0 < s := ha.trans hs.1
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), div_pow, Real.sq_sqrt hs0.le]
    have h1 : g s ^ 2 ≤ K ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hgK s hs) 2
    calc g s ^ 2 / s ≤ K ^ 2 / s := div_le_div_of_nonneg_right h1 hs0.le
      _ ≤ K ^ 2 / a := div_le_div_of_nonneg_left (by positivity) ha hs.1.le
  have hv : Integrable (fun s ↦ √s ^ 2) (volume.restrict (Ioc a b)) := by
    refine (integrable_const b).mono' (by fun_prop) ?_
    filter_upwards [hmem] with s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.sq_sqrt (ha.trans hs.1).le]
    exact hs.2
  have huv : Integrable (fun s ↦ g s / √s * √s) (volume.restrict (Ioc a b)) := by
    refine (integrable_const K).mono' (by fun_prop) ?_
    filter_upwards [hmem] with s hs
    have hs0 : 0 < √s := Real.sqrt_pos.2 (ha.trans hs.1)
    rw [Real.norm_eq_abs, div_mul_cancel₀ _ hs0.ne']
    exact hgK s hs
  have h := sq_integral_mul_le hu hv huv
  have e1 : ∫ s in Ioc a b, g s / √s * √s = ∫ s in Ioc a b, g s := by
    refine integral_congr_ae ?_
    filter_upwards [hmem] with s hs
    rw [div_mul_cancel₀ _ (Real.sqrt_pos.2 (ha.trans hs.1)).ne']
  have e2 : ∫ s in Ioc a b, (g s / √s) ^ 2 = ∫ s in Ioc a b, g s ^ 2 / s := by
    refine integral_congr_ae ?_
    filter_upwards [hmem] with s hs
    rw [div_pow, Real.sq_sqrt (ha.trans hs.1).le]
  have e3 : ∫ s in Ioc a b, √s ^ 2 = (b ^ 2 - a ^ 2) / 2 := by
    rw [integral_congr_ae (g := fun s ↦ s) (by
      filter_upwards [hmem] with s hs
      exact Real.sq_sqrt (ha.trans hs.1).le), ← intervalIntegral.integral_of_le hab, integral_id]
  rw [e1, e2, e3] at h
  exact h

theorem prod_ae_ne_zero :
    ∀ᵐ p ∂(gaussianReal 0 1).prod (gaussianReal 0 1), p.1 ≠ 0 ∧ p.2 ≠ 0 := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have h1 : (gaussianReal 0 1).prod (gaussianReal 0 1) ({0} ×ˢ univ) = 0 := by
    rw [Measure.prod_prod, measure_singleton, zero_mul]
  have h2 : (gaussianReal 0 1).prod (gaussianReal 0 1) (univ ×ˢ {0}) = 0 := by
    rw [Measure.prod_prod, measure_singleton, mul_zero]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1, measure_eq_zero_iff_ae_notMem.1 h2]
    with p hp1 hp2
  simp only [mem_prod, mem_singleton_iff, mem_univ, and_true, true_and] at hp1 hp2
  exact ⟨hp1, hp2⟩

noncomputable def layerWeight (p : ℝ × ℝ) (s : ℝ) : ℝ :=
  if min |p.1| |p.2| < s ∧ s ≤ max |p.1| |p.2| then
    (max |p.1| |p.2| ^ 2 - min |p.1| |p.2| ^ 2) / 2 else 0

theorem measurable_layerWeight : Measurable (Function.uncurry layerWeight) := by
  have hS : MeasurableSet {q : (ℝ × ℝ) × ℝ | min |q.1.1| |q.1.2| < q.2 ∧
      q.2 ≤ max |q.1.1| |q.1.2|} :=
    (measurableSet_lt (f := fun q : (ℝ × ℝ) × ℝ ↦ min |q.1.1| |q.1.2|) (g := fun q ↦ q.2)
      (by fun_prop) (by fun_prop)).inter
    (measurableSet_le (f := fun q : (ℝ × ℝ) × ℝ ↦ q.2) (g := fun q ↦ max |q.1.1| |q.1.2|)
      (by fun_prop) (by fun_prop))
  exact Measurable.ite hS (by fun_prop) measurable_const

theorem layerWeight_nonneg (p : ℝ × ℝ) (s : ℝ) : 0 ≤ layerWeight p s := by
  unfold layerWeight
  split_ifs
  · have h1 : 0 ≤ min |p.1| |p.2| := le_min (abs_nonneg _) (abs_nonneg _)
    have h2 := min_le_max (a := |p.1|) (b := |p.2|)
    nlinarith
  · exact le_rfl

theorem layerWeight_eq_zero {s : ℝ} (hs : s ≤ 0) (p : ℝ × ℝ) : layerWeight p s = 0 := by
  unfold layerWeight
  have h1 : 0 ≤ min |p.1| |p.2| := le_min (abs_nonneg _) (abs_nonneg _)
  simp only [show ¬ (min |p.1| |p.2| < s ∧ s ≤ max |p.1| |p.2|) from fun h ↦ by linarith [h.1],
    ite_false]

theorem layerWeight_le (p : ℝ × ℝ) (s : ℝ) : layerWeight p s ≤ p.1 ^ 2 + p.2 ^ 2 := by
  unfold layerWeight
  have h1 : max |p.1| |p.2| ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 := by
    rcases le_total |p.1| |p.2| with h | h
    · rw [max_eq_right h, sq_abs]; nlinarith [sq_nonneg p.1]
    · rw [max_eq_left h, sq_abs]; nlinarith [sq_nonneg p.2]
  split_ifs
  · nlinarith [sq_nonneg (min |p.1| |p.2|)]
  · positivity

theorem integral_layerWeight {s : ℝ} (hs : 0 < s) :
    ∫ p, layerWeight p s ∂(gaussianReal 0 1).prod (gaussianReal 0 1) = 2 * (s * phi s) := by
  set B : ℝ × ℝ → ℝ := {p : ℝ × ℝ | |p.2| < s ∧ s ≤ |p.1|}.indicator (fun p ↦ p.1 ^ 2 - p.2 ^ 2)
  have hBm : MeasurableSet {p : ℝ × ℝ | |p.2| < s ∧ s ≤ |p.1|} :=
    (measurableSet_lt (f := fun p : ℝ × ℝ ↦ |p.2|) (g := fun _ ↦ s) (by fun_prop)
      measurable_const).inter
      (measurableSet_le (f := fun _ : ℝ × ℝ ↦ s) (g := fun p ↦ |p.1|) measurable_const
        (by fun_prop))
  have hx2 : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)).integrable_sq
  have hBi : Integrable B ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    ((hx2.comp_fst (gaussianReal 0 1)).sub (hx2.comp_snd (gaussianReal 0 1))).indicator hBm
  have e : ∀ p : ℝ × ℝ, layerWeight p s = (B p + B p.swap) / 2 := by
    intro p
    have hsq1 : |p.1| ^ 2 = p.1 ^ 2 := sq_abs _
    have hsq2 : |p.2| ^ 2 = p.2 ^ 2 := sq_abs _
    simp only [layerWeight, B, indicator_apply, mem_ofPred_eq, Prod.fst_swap, Prod.snd_swap]
    rcases le_total |p.1| |p.2| with h | h
    · rw [min_eq_left h, max_eq_right h, hsq1, hsq2]
      have hB0 : ¬ (|p.2| < s ∧ s ≤ |p.1|) := fun h' ↦ by linarith [h'.1, h'.2]
      simp only [hB0]
      split_ifs <;> first | contradiction | ring
    · rw [min_eq_right h, max_eq_left h, hsq1, hsq2]
      have hB0 : ¬ (|p.1| < s ∧ s ≤ |p.2|) := fun h' ↦ by linarith [h'.1, h'.2]
      simp only [hB0]
      split_ifs <;> first | contradiction | ring
  simp_rw [e]
  have hBs : Integrable (fun p : ℝ × ℝ ↦ B p.swap) ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    hBi.swap
  rw [integral_div, integral_add hBi hBs, integral_prod_swap B,
    integral_mul_indicator_layerWeight hs]
  ring

theorem variance_le_of_antiderivative {g H : ℝ → ℝ} (hg : Measurable g) (hg0 : ∀ t, 0 ≤ g t)
    {K : ℝ} (hK : 0 ≤ K) (hgK : ∀ t, g t ≤ K * (1 + |t|)) (hH : Continuous H)
    (hHK : ∀ t, |H t| ≤ K * (1 + t ^ 2))
    (hHg : ∀ a b, 0 ≤ a → a ≤ b → H b - H a = ∫ s in Ioc a b, g s) :
    ∫ x, H |x| ^ 2 ∂gaussianReal 0 1 - (∫ x, H |x| ∂gaussianReal 0 1) ^ 2 ≤
      ∫ s in Ioi 0, g s ^ 2 * phi s := by
  set γ := gaussianReal 0 1
  have hfm : Continuous fun x ↦ H |x| := hH.comp continuous_abs
  have hf : Integrable (fun x ↦ H |x|) γ :=
    integrable_of_abs_le_gaussianReal hfm.aestronglyMeasurable K 1 fun t ↦ by
      simpa [sq_abs] using hHK |t|
  have hf2 : Integrable (fun x ↦ H |x| ^ 2) γ :=
    integrable_of_abs_le_gaussianReal (by fun_prop) (K ^ 2) 2 fun t ↦ by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs, ← mul_pow]
      have := hHK |t|
      rw [sq_abs] at this
      exact pow_le_pow_left₀ (abs_nonneg _) this 2
  have hV := integral_prod_sub_sq hf hf2
  have hgφ : Integrable (fun s ↦ g s ^ 2 * phi s) := by
    refine (((integrable_pow_mul_phi 0).add (integrable_pow_mul_phi 2)).const_mul
      (2 * K ^ 2)).mono' (by fun_prop) (ae_of_all _ fun t ↦ ?_)
    simp only [Pi.add_apply, pow_zero, one_mul]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (phi_nonneg t))]
    have h1 : g t ^ 2 ≤ (K * (1 + |t|)) ^ 2 := pow_le_pow_left₀ (hg0 t) (hgK t) 2
    have h2 : (K * (1 + |t|)) ^ 2 ≤ 2 * K ^ 2 * (1 + t ^ 2) := by
      rw [mul_pow]
      nlinarith [sq_nonneg (1 - |t|), sq_abs t, sq_nonneg K]
    nlinarith [phi_nonneg t]
  have hint : Integrable (fun p : ℝ × ℝ ↦ (H |p.1| - H |p.2|) ^ 2) (γ.prod γ) := by
    refine (((hf2.comp_fst γ).add (hf2.comp_snd γ)).const_mul 2).mono' (by fun_prop)
      (ae_of_all _ fun p ↦ ?_)
    simp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (H |p.1| + H |p.2|)]
  have hsq : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2) (γ.prod γ) := by
    have hx2 : Integrable (fun x : ℝ ↦ x ^ 2) γ :=
      (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)).integrable_sq
    exact (hx2.comp_fst γ).add (hx2.comp_snd γ)
  suffices hmain : ∫ p, (H |p.1| - H |p.2|) ^ 2 ∂(γ.prod γ) ≤
      2 * ∫ s in Ioi 0, g s ^ 2 * phi s by linarith
  have hnn : 0 ≤ ∫ s in Ioi 0, g s ^ 2 * phi s :=
    setIntegral_nonneg measurableSet_Ioi fun s _ ↦ mul_nonneg (sq_nonneg _) (phi_nonneg s)
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
    ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun p ↦ sq_nonneg _)]
  set Φ : ℝ × ℝ → ℝ → ℝ≥0∞ := fun p s ↦
    ENNReal.ofReal (g s ^ 2 / s) * ENNReal.ofReal (layerWeight p s)
  have hpt : ∀ᵐ p ∂γ.prod γ, ENNReal.ofReal ((H |p.1| - H |p.2|) ^ 2) ≤ ∫⁻ s, Φ p s := by
    filter_upwards [prod_ae_ne_zero] with p hp
    set lo := min |p.1| |p.2|
    set hi := max |p.1| |p.2|
    have hlo : 0 < lo := lt_min (abs_pos.2 hp.1) (abs_pos.2 hp.2)
    have hlh : lo ≤ hi := min_le_max
    have e1 : (H |p.1| - H |p.2|) ^ 2 = (H hi - H lo) ^ 2 := by
      rcases le_total |p.1| |p.2| with h | h
      · simp only [lo, hi, min_eq_left h, max_eq_right h]
        ring
      · simp only [lo, hi, min_eq_right h, max_eq_left h]
    rw [e1, hHg _ _ hlo.le hlh]
    have hgb : ∀ t ∈ Ioc lo hi, |g t| ≤ K * (1 + hi) := fun t ht ↦ by
      rw [abs_of_nonneg (hg0 t)]
      refine (hgK t).trans (mul_le_mul_of_nonneg_left ?_ hK)
      rw [abs_of_pos (hlo.trans ht.1)]
      linarith [ht.2]
    have hcs := sq_setIntegral_Ioc_le hg hgb hlo hlh
    have hI : IntegrableOn (fun s ↦ g s ^ 2 / s) (Ioc lo hi) := by
      refine (integrable_const ((K * (1 + hi)) ^ 2 / lo)).mono'
        ((hg.pow_const 2).div measurable_id).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hs0 : 0 < s := hlo.trans hs.1
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) hs0.le)]
      have h1 : g s ^ 2 ≤ (K * (1 + hi)) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hgb s hs) 2
      calc g s ^ 2 / s ≤ (K * (1 + hi)) ^ 2 / s := div_le_div_of_nonneg_right h1 hs0.le
        _ ≤ (K * (1 + hi)) ^ 2 / lo := div_le_div_of_nonneg_left (by positivity) hlo hs.1.le
    have hc0 : 0 ≤ (hi ^ 2 - lo ^ 2) / 2 := by nlinarith
    have hgm2 : Measurable fun s ↦ ENNReal.ofReal (g s ^ 2 / s) :=
      ((hg.pow_const 2).div measurable_id).ennreal_ofReal
    calc ENNReal.ofReal ((∫ s in Ioc lo hi, g s) ^ 2)
        ≤ ENNReal.ofReal ((∫ s in Ioc lo hi, g s ^ 2 / s) * ((hi ^ 2 - lo ^ 2) / 2)) :=
          ENNReal.ofReal_le_ofReal hcs
      _ = ∫⁻ s, Φ p s := by
        rw [ENNReal.ofReal_mul (setIntegral_nonneg measurableSet_Ioc fun s hs ↦
          div_nonneg (sq_nonneg _) (hlo.trans hs.1).le),
          ofReal_integral_eq_lintegral_ofReal hI (by
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
            exact div_nonneg (sq_nonneg _) (hlo.trans hs.1).le),
          ← lintegral_mul_const _ hgm2,
          ← lintegral_indicator measurableSet_Ioc]
        refine lintegral_congr fun s ↦ ?_
        have hb : layerWeight p s = if lo < s ∧ s ≤ hi then (hi ^ 2 - lo ^ 2) / 2 else 0 := rfl
        simp only [Φ, hb, indicator_apply, mem_Ioc]
        split_ifs <;> simp
  have hΦm : Measurable (Function.uncurry Φ) := by
    have hb := measurable_layerWeight.ennreal_ofReal
    have hgm : Measurable fun q : (ℝ × ℝ) × ℝ ↦ ENNReal.ofReal (g q.2 ^ 2 / q.2) :=
      ((hg.comp measurable_snd).pow_const 2 |>.div measurable_snd).ennreal_ofReal
    exact hgm.mul hb
  have hinner : ∀ s, ∫⁻ p, Φ p s ∂γ.prod γ =
      (Ioi 0).indicator (fun s ↦ ENNReal.ofReal (2 * (g s ^ 2 * phi s))) s := by
    intro s
    have hbm : Measurable fun p : ℝ × ℝ ↦ layerWeight p s :=
      measurable_layerWeight.comp (measurable_id.prodMk measurable_const)
    show ∫⁻ p, ENNReal.ofReal (g s ^ 2 / s) * ENNReal.ofReal (layerWeight p s) ∂γ.prod γ = _
    rw [lintegral_const_mul _ hbm.ennreal_ofReal]
    by_cases hs : 0 < s
    · have hbi : Integrable (fun p : ℝ × ℝ ↦ layerWeight p s) (γ.prod γ) :=
        hsq.mono' hbm.aestronglyMeasurable (ae_of_all _ fun p ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (layerWeight_nonneg p s)]
          exact layerWeight_le p s)
      rw [indicator_of_mem (mem_Ioi.2 hs), ← ofReal_integral_eq_lintegral_ofReal hbi
        (ae_of_all _ fun p ↦ layerWeight_nonneg p s), integral_layerWeight hs,
        ← ENNReal.ofReal_mul (div_nonneg (sq_nonneg _) hs.le)]
      congr 1
      field_simp
    · rw [indicator_of_notMem (fun h ↦ hs h)]
      simp [layerWeight_eq_zero (not_lt.1 hs)]
  calc ∫⁻ p, ENNReal.ofReal ((H |p.1| - H |p.2|) ^ 2) ∂γ.prod γ
      ≤ ∫⁻ p, (∫⁻ s, Φ p s) ∂γ.prod γ := lintegral_mono_ae hpt
    _ = ∫⁻ s, ∫⁻ p, Φ p s ∂γ.prod γ := lintegral_lintegral_swap hΦm.aemeasurable
    _ = ∫⁻ s, (Ioi 0).indicator (fun s ↦ ENNReal.ofReal (2 * (g s ^ 2 * phi s))) s :=
        lintegral_congr hinner
    _ = ENNReal.ofReal (2 * ∫ s in Ioi 0, g s ^ 2 * phi s) := by
        rw [lintegral_indicator measurableSet_Ioi, ← ofReal_integral_eq_lintegral_ofReal
          (hgφ.const_mul 2).integrableOn (ae_of_all _ fun s ↦
            mul_nonneg zero_le_two (mul_nonneg (sq_nonneg _) (phi_nonneg s))),
          integral_const_mul]

theorem variance_shift {f : ℝ → ℝ} (hf : Integrable f (gaussianReal 0 1))
    (hf2 : Integrable (fun x ↦ f x ^ 2) (gaussianReal 0 1)) (c : ℝ) :
    ∫ x, (f x + c) ^ 2 ∂gaussianReal 0 1 - (∫ x, (f x + c) ∂gaussianReal 0 1) ^ 2 =
      ∫ x, f x ^ 2 ∂gaussianReal 0 1 - (∫ x, f x ∂gaussianReal 0 1) ^ 2 := by
  have e : ∀ x, (f x + c) ^ 2 = f x ^ 2 + 2 * c * f x + c ^ 2 := fun x ↦ by ring
  simp_rw [e]
  have i1 : Integrable (fun x ↦ f x ^ 2 + 2 * c * f x) (gaussianReal 0 1) :=
    hf2.add (hf.const_mul _)
  have i2 : Integrable (fun x ↦ 2 * c * f x) (gaussianReal 0 1) := hf.const_mul _
  rw [integral_add i1 (integrable_const _), integral_add hf2 i2, integral_add hf
    (integrable_const _), integral_const_mul, integral_const, integral_const]
  simp
  ring

theorem setIntegral_Ioc_indicator_Ioi {r a b : ℝ} (F : ℝ → ℝ) :
    ∫ s in Ioc a b, (Ioi r).indicator F s = ∫ s in Ioc (max a r) b, F s := by
  rw [setIntegral_indicator measurableSet_Ioi, Ioc_inter_Ioi]

theorem variance_max_abs_le {r : ℝ} (hr : 0 ≤ r) :
    ∫ x, max |x| r ^ 2 ∂gaussianReal 0 1 - (∫ x, max |x| r ∂gaussianReal 0 1) ^ 2 ≤
      normalTail r := by
  have hH : Continuous fun w : ℝ ↦ max w r - r := by fun_prop
  have hHK : ∀ t : ℝ, |max t r - r| ≤ 1 * (1 + t ^ 2) := fun t ↦ by
    rw [one_mul]
    refine le_trans ?_ (abs_le_one_add_sq t)
    rw [abs_le]
    constructor
    · linarith [le_max_right t r, abs_nonneg t]
    · rcases le_total t r with h | h
      · rw [max_eq_right h]; linarith [abs_nonneg t]
      · rw [max_eq_left h]; linarith [le_abs_self t]
  have h := variance_le_of_antiderivative (g := (Ioi r).indicator fun _ ↦ (1 : ℝ))
    (H := fun w ↦ max w r - r) (measurable_const.indicator measurableSet_Ioi)
    (fun t ↦ by by_cases ht : t ∈ Ioi r <;> simp [ht]) zero_le_one
    (fun t ↦ by
      by_cases ht : t ∈ Ioi r <;> simp only [indicator_apply, ht, ↓reduceIte] <;>
        linarith [abs_nonneg t])
    hH hHK (fun a b ha hab ↦ by
      rw [setIntegral_Ioc_indicator_Ioi, setIntegral_const, smul_eq_mul, mul_one,
        Real.volume_real_Ioc]
      rcases le_total b r with h | h
      · rw [max_eq_right h, max_eq_right (hab.trans h),
          max_eq_right (by linarith [le_max_right a r])]
        ring
      · rw [max_eq_left h, max_eq_left (by linarith [max_le hab h] : 0 ≤ b - max a r)]
        ring)
  have hf : Integrable (fun x : ℝ ↦ max |x| r - r) (gaussianReal 0 1) :=
    integrable_of_abs_le_gaussianReal (by fun_prop) 1 1 fun t ↦ by
      simpa [sq_abs] using hHK |t|
  have hf2 : Integrable (fun x : ℝ ↦ (max |x| r - r) ^ 2) (gaussianReal 0 1) :=
    integrable_of_abs_le_gaussianReal (by fun_prop) 1 2 fun t ↦ by
      rw [abs_of_nonneg (sq_nonneg _), one_mul, ← sq_abs]
      have := hHK |t|
      rw [one_mul, sq_abs] at this
      exact pow_le_pow_left₀ (abs_nonneg _) this 2
  have e : ∫ s in Ioi 0, ((Ioi r).indicator (fun _ ↦ (1 : ℝ)) s) ^ 2 * phi s = normalTail r := by
    have e1 : ∀ s, ((Ioi r).indicator (fun _ ↦ (1 : ℝ)) s) ^ 2 * phi s = (Ioi r).indicator phi s :=
      fun s ↦ by by_cases hs : s ∈ Ioi r <;> simp [hs]
    simp_rw [e1]
    rw [setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, max_eq_right hr]
    rfl
  have hv := variance_shift hf hf2 r
  simp only [sub_add_cancel] at hv
  rw [hv]
  exact e ▸ h

theorem variance_max_sq_le {r : ℝ} (hr : 0 ≤ r) :
    ∫ x, max (x ^ 2) (r ^ 2) ^ 2 ∂gaussianReal 0 1 -
      (∫ x, max (x ^ 2) (r ^ 2) ∂gaussianReal 0 1) ^ 2 ≤ 4 * ∫ x in Ioi r, x ^ 2 * phi x := by
  have hH : Continuous fun w : ℝ ↦ max (w ^ 2) (r ^ 2) - r ^ 2 := by fun_prop
  have hHK : ∀ t : ℝ, |max (t ^ 2) (r ^ 2) - r ^ 2| ≤ 2 * (1 + t ^ 2) := fun t ↦ by
    rw [abs_le]
    constructor
    · nlinarith [le_max_right (t ^ 2) (r ^ 2), sq_nonneg t]
    · rcases le_total (t ^ 2) (r ^ 2) with h | h
      · rw [max_eq_right h]; nlinarith [sq_nonneg t]
      · rw [max_eq_left h]; nlinarith [sq_nonneg r]
  have hmaxsq : ∀ w, 0 ≤ w → max (w ^ 2) (r ^ 2) = max w r ^ 2 := fun w hw ↦ by
    rcases le_total w r with h | h
    · rw [max_eq_right h, max_eq_right (pow_le_pow_left₀ hw h 2)]
    · rw [max_eq_left h, max_eq_left (pow_le_pow_left₀ hr h 2)]
  have h := variance_le_of_antiderivative (g := (Ioi r).indicator fun s ↦ 2 * s)
    (H := fun w ↦ max (w ^ 2) (r ^ 2) - r ^ 2) ((measurable_const.mul measurable_id).indicator
      measurableSet_Ioi)
    (fun t ↦ by
      by_cases ht : t ∈ Ioi r
      · simp only [indicator_of_mem ht]; linarith [hr.trans_lt (mem_Ioi.1 ht)]
      · simp [ht]) zero_le_two
    (fun t ↦ by
      by_cases ht : t ∈ Ioi r
      · simp only [indicator_of_mem ht]; linarith [le_abs_self t]
      · simp only [indicator_of_notMem ht]; linarith [abs_nonneg t])
    hH hHK (fun a b ha hab ↦ by
      rw [setIntegral_Ioc_indicator_Ioi, hmaxsq b (ha.trans hab), hmaxsq a ha]
      rcases le_total b r with h | h
      · rw [max_eq_right h, max_eq_right (hab.trans h), Ioc_eq_empty (not_lt.2 h)]
        simp
      · rw [max_eq_left h, ← intervalIntegral.integral_of_le (max_le hab h),
          intervalIntegral.integral_const_mul, integral_id]
        ring)
  have hf : Integrable (fun x : ℝ ↦ max (x ^ 2) (r ^ 2) - r ^ 2) (gaussianReal 0 1) :=
    integrable_of_abs_le_gaussianReal (by fun_prop) 2 1 fun t ↦ by simpa using hHK t
  have hf2 : Integrable (fun x : ℝ ↦ (max (x ^ 2) (r ^ 2) - r ^ 2) ^ 2) (gaussianReal 0 1) :=
    integrable_of_abs_le_gaussianReal (by fun_prop) 4 2 fun t ↦ by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      have := pow_le_pow_left₀ (abs_nonneg _) (hHK t) 2
      nlinarith [this]
  have e : ∫ s in Ioi 0, ((Ioi r).indicator (fun s ↦ 2 * s) s) ^ 2 * phi s =
      4 * ∫ x in Ioi r, x ^ 2 * phi x := by
    have e1 : ∀ s, ((Ioi r).indicator (fun s ↦ 2 * s) s) ^ 2 * phi s =
        (Ioi r).indicator (fun s ↦ 4 * (s ^ 2 * phi s)) s :=
      fun s ↦ by by_cases hs : s ∈ Ioi r <;> simp only [indicator_apply, hs, ↓reduceIte] <;> ring
    simp_rw [e1]
    rw [setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, max_eq_right hr,
      integral_const_mul]
  have hv := variance_shift hf hf2 (r ^ 2)
  simp only [sq_abs, sub_add_cancel] at hv h
  rw [hv]
  exact e ▸ h

end B0071
