module

public import B0142.OneDim.Intervals
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.Convex.Slope
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Real Set Filter Topology

theorem exists_mem_Icc_abs_sub_le {H : ℝ → ℝ} (hc : Continuous H)
    (hint : Integrable (fun z ↦ |H z - 1|) (gaussianReal 0 1)) {η : ℝ}
    (hη : ∫ z, |H z - 1| ∂gaussianReal 0 1 ≤ η) {a b c : ℝ} (hab : a ≤ b) (hc0 : 0 < c)
    (hI : ENNReal.ofReal c ≤ gaussianReal 0 1 (Icc a b)) : ∃ z ∈ Icc a b, |H z - 1| ≤ η / c := by
  by_contra hcon
  push Not at hcon
  obtain ⟨z₀, hz₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hab)
    ((hc.sub continuous_const).abs.continuousOn)
  have hm := hcon z₀ hz₀
  have h1 : ∫ z in Icc a b, |H z - 1| ∂gaussianReal 0 1 ≤ ∫ z, |H z - 1| ∂gaussianReal 0 1 :=
    setIntegral_le_integral hint (ae_of_all _ fun z ↦ abs_nonneg _)
  have h2 : ∫ z in Icc a b, |H z₀ - 1| ∂gaussianReal 0 1 ≤
      ∫ z in Icc a b, |H z - 1| ∂gaussianReal 0 1 :=
    setIntegral_mono_on (integrable_const _).integrableOn hint.integrableOn measurableSet_Icc
      fun z hz ↦ hmin hz
  rw [setIntegral_const, smul_eq_mul] at h2
  have h3 : c ≤ (gaussianReal 0 1).real (Icc a b) := by
    rw [measureReal_def]
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 hI
  have h4 : η < |H z₀ - 1| * c := by
    rw [div_lt_iff₀ hc0] at hm
    exact hm
  have h5 : |H z₀ - 1| * c ≤ (gaussianReal 0 1).real (Icc a b) * |H z₀ - 1| := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
  linarith

theorem slope_le_slope_of_convexOn {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f) {x₁ x₂ y₁ y₂ : ℝ}
    (h₁ : x₁ < x₂) (h₂ : y₁ < y₂) (hx : x₁ ≤ y₁) (hy : x₂ ≤ y₂) :
    (f x₂ - f x₁) / (x₂ - x₁) ≤ (f y₂ - f y₁) / (y₂ - y₁) := by
  have three : ∀ a b c : ℝ, a < b → b < c →
      (f b - f a) / (b - a) ≤ (f c - f a) / (c - a) ∧
        (f c - f a) / (c - a) ≤ (f c - f b) / (c - b) := by
    intro a b c hab hbc
    have h := hf.slope_mono_adjacent (mem_univ a) (mem_univ c) hab hbc
    rw [div_le_div_iff₀ (by linarith) (by linarith)] at h
    constructor
    · rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    · rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
  have step1 : (f x₂ - f x₁) / (x₂ - x₁) ≤ (f y₂ - f x₁) / (y₂ - x₁) := by
    rcases eq_or_lt_of_le hy with h | h
    · rw [h]
    · exact (three x₁ x₂ y₂ h₁ h).1
  have step2 : (f y₂ - f x₁) / (y₂ - x₁) ≤ (f y₂ - f y₁) / (y₂ - y₁) := by
    rcases eq_or_lt_of_le hx with h | h
    · rw [h]
    · exact (three x₁ y₁ y₂ h h₂).2
  exact step1.trans step2

theorem convexOn_near_one {H : ℝ → ℝ} (hH : ConvexOn ℝ univ H)
    (hint : Integrable (fun z ↦ |H z - 1|) (gaussianReal 0 1)) {η : ℝ}
    (hη : ∫ z, |H z - 1| ∂gaussianReal 0 1 ≤ η) :
    (∀ x y, -1 ≤ x → x < y → y ≤ 1 → |(H y - H x) / (y - x)| ≤ 5832 * η) ∧
      ∀ z, |z| ≤ 1 → |H z - 1| ≤ 16038 * η := by
  have hc : Continuous H := continuousOn_univ.1 (hH.continuousOn isOpen_univ)
  have hp : ∀ a b : ℝ, a + 1 / 2 ≤ b → |a| ≤ 3 → |b| ≤ 3 →
      ∃ z ∈ Icc a b, |H z - 1| ≤ 1458 * η := by
    intro a b hab ha hb
    obtain ⟨z, hz, hz'⟩ := exists_mem_Icc_abs_sub_le hc hint hη (by linarith)
      (by norm_num : (0 : ℝ) < 1 / 1458)
      (le_trans (ENNReal.ofReal_le_ofReal (by linarith)) (gaussianReal_Icc_ge (by linarith) ha hb))
    refine ⟨z, hz, ?_⟩
    rw [div_eq_mul_inv] at hz'
    norm_num at hz'
    linarith
  obtain ⟨a, ha, hHa⟩ := hp (-3) (-2) (by norm_num) (by norm_num [abs_of_neg])
    (by norm_num [abs_of_neg])
  obtain ⟨a', ha', hHa'⟩ := hp (-3 / 2) (-1) (by norm_num) (by norm_num [abs_of_neg])
    (by norm_num [abs_of_neg])
  obtain ⟨b', hb', hHb'⟩ := hp 1 (3 / 2) (by norm_num) (by norm_num) (by norm_num [abs_of_pos])
  obtain ⟨b, hb, hHb⟩ := hp 2 3 (by norm_num) (by norm_num) (by norm_num)
  have hη0 : 0 ≤ η := le_trans (integral_nonneg fun z ↦ abs_nonneg _) hη
  have hslope : ∀ u v, u + 1 / 2 ≤ v → |H u - 1| ≤ 1458 * η → |H v - 1| ≤ 1458 * η →
      |(H v - H u) / (v - u)| ≤ 5832 * η := by
    intro u v huv hu hv
    rw [abs_div, abs_of_pos (by linarith : 0 < v - u), div_le_iff₀ (by linarith)]
    have : |H v - H u| ≤ 2916 * η := by
      have := abs_sub_le (H v) 1 (H u)
      rw [abs_sub_comm 1 (H u)] at this
      linarith
    nlinarith
  have hlow := hslope a a' (by linarith [ha.2, ha'.1]) hHa hHa'
  have hupp := hslope b' b (by linarith [hb.1, hb'.2]) hHb' hHb
  have hcmp : ∀ x y, a' ≤ x → x < y → y ≤ b' →
      (H a' - H a) / (a' - a) ≤ (H y - H x) / (y - x) ∧
        (H y - H x) / (y - x) ≤ (H b - H b') / (b - b') := by
    intro x y hx hxy hy
    exact ⟨slope_le_slope_of_convexOn hH (by linarith [ha.2, ha'.1]) hxy
        (by linarith [ha.2, ha'.1]) (by linarith),
      slope_le_slope_of_convexOn hH hxy (by linarith [hb.1, hb'.2]) (by linarith)
        (by linarith [hb.1, hb'.2])⟩
  have hsl : ∀ x y, a' ≤ x → x < y → y ≤ b' → |(H y - H x) / (y - x)| ≤ 5832 * η := by
    intro x y hx hxy hy
    obtain ⟨h1, h2⟩ := hcmp x y hx hxy hy
    rw [abs_le] at hlow hupp ⊢
    constructor <;> linarith
  refine ⟨fun x y hx hxy hy ↦ hsl x y (by linarith [ha'.2]) hxy (by linarith [hb'.1]), ?_⟩
  intro z hz
  obtain ⟨hz1, hz2⟩ := abs_le.1 hz
  rcases eq_or_lt_of_le (show z ≤ b' by linarith [hb'.1]) with h | h
  · rw [h]
    linarith
  · have h1 := hsl z b' (by linarith [ha'.2]) h le_rfl
    rw [abs_div, abs_of_pos (by linarith : 0 < b' - z), div_le_iff₀ (by linarith)] at h1
    have h2 : |H z - 1| ≤ |H b' - 1| + |H b' - H z| := by
      have := abs_sub_le (H z) (H b') 1
      rw [abs_sub_comm (H z) (H b')] at this
      linarith
    have h3 : 5832 * η * (b' - z) ≤ 5832 * η * (5 / 2) :=
      mul_le_mul_of_nonneg_left (by linarith [hb'.2]) (by positivity)
    linarith

theorem sq_sub_le_of_convexOn_log {f : ℝ → ℝ} (hpos : ∀ x, 0 < f x)
    (hlog : ConvexOn ℝ univ (fun x ↦ log (f x))) (x h : ℝ) :
    (f (x + h) - f x) ^ 2 ≤ f (x + h) * (f (x + h) - 2 * f x + f (x - h)) := by
  have hc := hlog.2 (mem_univ (x - h)) (mem_univ (x + h)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hc
  have hx : 1 / 2 * (x - h) + 1 / 2 * (x + h) = x := by ring
  rw [hx] at hc
  have h2 : f x ^ 2 ≤ f (x - h) * f (x + h) := by
    have h3 : 2 * log (f x) ≤ log (f (x - h) * f (x + h)) := by
      rw [log_mul (hpos _).ne' (hpos _).ne']
      linarith
    have h4 : log (f x ^ 2) ≤ log (f (x - h) * f (x + h)) := by
      rw [log_pow]
      push_cast
      exact h3
    exact (log_le_log_iff (by have := hpos x; positivity)
      (mul_pos (hpos _) (hpos _))).1 h4
  nlinarith

end B0142
