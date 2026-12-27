module

public import B0142.Coupling.PositivePart
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal

theorem ofReal_sq_eq_lintegral_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    ENNReal.ofReal (x ^ 2) =
      ∫⁻ u in Ioi (0 : ℝ), 2 * (ENNReal.ofReal (x - u) + ENNReal.ofReal (-x - u)) := by
  have h0 : ∀ u ∈ Ioi (0 : ℝ), 2 * (ENNReal.ofReal (x - u) + ENNReal.ofReal (-x - u)) =
      2 * ENNReal.ofReal (x - u) := by
    intro u hu
    have : -x - u ≤ 0 := by
      have : (0 : ℝ) < u := hu
      linarith
    rw [ENNReal.ofReal_of_nonpos this, add_zero]
  rw [setLIntegral_congr_fun measurableSet_Ioi h0, lintegral_const_mul _
    (by fun_prop : Measurable fun u : ℝ ↦ ENNReal.ofReal (x - u))]
  have hsplit : Ioi (0 : ℝ) = Ioc 0 x ∪ Ioi x := (Ioc_union_Ioi_eq_Ioi hx).symm
  rw [hsplit, lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)]
  have hz : ∫⁻ u in Ioi x, ENNReal.ofReal (x - u) = 0 := by
    rw [setLIntegral_congr_fun measurableSet_Ioi (g := fun _ ↦ 0) fun u hu ↦ by
      have : x - u ≤ 0 := by
        have : x < u := hu
        linarith
      exact ENNReal.ofReal_of_nonpos this]
    simp
  rw [hz, add_zero, ← ofReal_integral_eq_lintegral_ofReal (f := fun u ↦ x - u)
    ((by fun_prop : Continuous fun u : ℝ ↦ x - u).integrableOn_Ioc)
    ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun u hu ↦ by
      simp only [Pi.zero_apply]
      linarith [hu.2]))]
  rw [← intervalIntegral.integral_of_le hx, intervalIntegral.integral_sub
    intervalIntegrable_const intervalIntegral.intervalIntegrable_id, integral_id,
    intervalIntegral.integral_const]
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  simp only [smul_eq_mul, sub_zero]
  ring

theorem ofReal_sq_eq_lintegral (x : ℝ) :
    ENNReal.ofReal (x ^ 2) =
      ∫⁻ u in Ioi (0 : ℝ), 2 * (ENNReal.ofReal (x - u) + ENNReal.ofReal (-x - u)) := by
  rcases le_total 0 x with hx | hx
  · exact ofReal_sq_eq_lintegral_of_nonneg hx
  · have h := ofReal_sq_eq_lintegral_of_nonneg (neg_nonneg.2 hx)
    rw [neg_sq, neg_neg] at h
    rw [h]
    refine setLIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    rw [add_comm]

theorem lintegral_sq_countermonotone_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ] {A B : Ω → ℝ}
    (hA : Measurable A) (hB : Measurable B) {f g : ℝ → ℝ} (hf : Monotone f) (hg : Antitone g)
    (hfA : μ.map f = P.map A) (hgB : μ.map g = P.map B) :
    ∫⁻ z, ENNReal.ofReal ((f z + g z) ^ 2) ∂μ ≤ ∫⁻ ω, ENNReal.ofReal ((A ω + B ω) ^ 2) ∂P := by
  have hfA' : μ.map (fun z ↦ -f z) = P.map (fun ω ↦ -A ω) := by
    rw [map_neg_eq hf.measurable, hfA, ← map_neg_eq hA]
  have hgB' : μ.map (fun z ↦ -g z) = P.map (fun ω ↦ -B ω) := by
    rw [map_neg_eq hg.measurable, hgB, ← map_neg_eq hB]
  have hfm := hf.measurable
  have hgm := hg.measurable
  simp_rw [ofReal_sq_eq_lintegral]
  have m1 : Measurable (Function.uncurry fun (z : ℝ) (u : ℝ) ↦
      2 * (ENNReal.ofReal (f z + g z - u) + ENNReal.ofReal (-(f z + g z) - u))) := by
    have : Measurable fun p : ℝ × ℝ ↦ f p.1 + g p.1 - p.2 :=
      ((hfm.comp measurable_fst).add (hgm.comp measurable_fst)).sub measurable_snd
    have h2 : Measurable fun p : ℝ × ℝ ↦ -(f p.1 + g p.1) - p.2 :=
      ((hfm.comp measurable_fst).add (hgm.comp measurable_fst)).neg.sub measurable_snd
    exact measurable_const.mul (this.ennreal_ofReal.add h2.ennreal_ofReal)
  have m2 : Measurable (Function.uncurry fun (ω : Ω) (u : ℝ) ↦
      2 * (ENNReal.ofReal (A ω + B ω - u) + ENNReal.ofReal (-(A ω + B ω) - u))) := by
    have : Measurable fun p : Ω × ℝ ↦ A p.1 + B p.1 - p.2 :=
      ((hA.comp measurable_fst).add (hB.comp measurable_fst)).sub measurable_snd
    have h2 : Measurable fun p : Ω × ℝ ↦ -(A p.1 + B p.1) - p.2 :=
      ((hA.comp measurable_fst).add (hB.comp measurable_fst)).neg.sub measurable_snd
    exact measurable_const.mul (this.ennreal_ofReal.add h2.ennreal_ofReal)
  rw [lintegral_lintegral_swap m1.aemeasurable, lintegral_lintegral_swap m2.aemeasurable]
  refine lintegral_mono fun u ↦ ?_
  have e1 : ∀ z, 2 * (ENNReal.ofReal (f z + g z - u) + ENNReal.ofReal (-(f z + g z) - u)) =
      2 * ENNReal.ofReal (f z + g z - u) + 2 * ENNReal.ofReal (-g z + -f z - u) := by
    intro z
    rw [mul_add]
    congr 3
    ring
  have e2 : ∀ ω, 2 * (ENNReal.ofReal (A ω + B ω - u) + ENNReal.ofReal (-(A ω + B ω) - u)) =
      2 * ENNReal.ofReal (A ω + B ω - u) + 2 * ENNReal.ofReal (-B ω + -A ω - u) := by
    intro ω
    rw [mul_add]
    congr 3
    ring
  simp_rw [e1, e2]
  rw [lintegral_add_left (by fun_prop), lintegral_add_left (by fun_prop),
    lintegral_const_mul _ (by fun_prop), lintegral_const_mul _ (by fun_prop),
    lintegral_const_mul _ (by fun_prop), lintegral_const_mul _ (by fun_prop)]
  have h1 := lintegral_posPart_countermonotone_le hA hB hf hg hfA hgB u
  have h2 := lintegral_posPart_countermonotone_le hB.neg hA.neg (fun a b h ↦ neg_le_neg (hg h))
    (fun a b h ↦ neg_le_neg (hf h)) hgB' hfA' u
  gcongr
  exact h2

end B0142
