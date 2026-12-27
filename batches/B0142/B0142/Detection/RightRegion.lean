module

public import B0142.Detection.Endpoints
public import B0142.Detection.Minimum
public import B0142.Detection.TwoPoint
public import B0142.OneDim.Danskin
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.Order.Compact

@[expose] public section

namespace B0142

open Real Set Filter Topology

theorem continuous_cdfDifference_triple :
    Continuous fun r : ℝ × ℝ × ℝ ↦ cdfDifference r.1 r.2.1 r.2.2 := by
  unfold cdfDifference
  have := continuous_normalCDF
  fun_prop

theorem continuous_mixtureDensity_triple :
    Continuous fun r : ℝ × ℝ × ℝ ↦ mixtureDensity r.1 r.2.1 r.2.2 := by
  unfold mixtureDensity
  fun_prop

theorem false_of_stationary_endpoints {c u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (h1 : 2⁻¹ * (normalPDF (c + u) + normalPDF (c - v)) = normalPDF c)
    (h2 : 2 * (normalPDF (c - u) * normalPDF (c + v)) =
      normalPDF (c + u) * normalPDF (c + v) + normalPDF (c - v) * normalPDF (c - u)) : False := by
  have e1 := normalPDF_sub_eq (-u) c
  have e2 := normalPDF_sub_eq v c
  have e3 := normalPDF_sub_eq u c
  have e4 := normalPDF_sub_eq (-v) c
  rw [sub_neg_eq_add] at e1 e4
  set k := normalPDF c
  set A := exp (-u * c - (-u) ^ 2 / 2)
  set B := exp (v * c - v ^ 2 / 2)
  set X := exp (u * c - u ^ 2 / 2)
  set Y := exp (-v * c - (-v) ^ 2 / 2)
  have hk : 0 < k := normalPDF_pos c
  have hA : 0 < A := exp_pos _
  have hB : 0 < B := exp_pos _
  have hX : 0 < X := exp_pos _
  have hY : 0 < Y := exp_pos _
  have hAX : A * X < 1 := by
    rw [← exp_add]
    exact exp_lt_one_iff.2 (by nlinarith)
  have hBY : B * Y < 1 := by
    rw [← exp_add]
    exact exp_lt_one_iff.2 (by nlinarith)
  rw [e1, e2] at h1
  rw [e1, e2, e3, e4] at h2
  have hsum : A + B = 2 := by
    have h : k * (A + B - 2) = 0 := by linear_combination 2 * h1
    rcases mul_eq_zero.1 h with h | h
    · linarith
    · linarith
  have hprod : 2 * (X * Y) = A * Y + B * X := by
    have h : k * k * (2 * (X * Y) - (A * Y + B * X)) = 0 := by linear_combination h2
    rcases mul_eq_zero.1 h with h | h
    · nlinarith
    · linarith
  have h3 : A * A * (X * Y) < A * Y := by
    calc A * A * (X * Y) = (A * X) * (A * Y) := by ring
      _ < 1 * (A * Y) := mul_lt_mul_of_pos_right hAX (mul_pos hA hY)
      _ = A * Y := one_mul _
  have h4 : B * B * (X * Y) < B * X := by
    calc B * B * (X * Y) = (B * Y) * (B * X) := by ring
      _ < 1 * (B * X) := mul_lt_mul_of_pos_right hBY (mul_pos hB hX)
      _ = B * X := one_mul _
  have hXY : 0 < X * Y := mul_pos hX hY
  have h5 : A * A + B * B < 2 := by
    by_contra hc
    push Not at hc
    nlinarith [mul_le_mul_of_nonneg_right hc hXY.le]
  nlinarith [sq_nonneg (A - B)]

theorem minimalMixtureDistance_le_of_eq_one {a b h c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hh : |h| < b) (he : 2 * normalCDF a - 1 ≤ normalCDF (c - h + b) - normalCDF (c - h - b))
    (hc0 : 0 ≤ c) (hρ : mixtureDensity b h c = 1) :
    minimalMixtureDistance a ≤ cdfDifference b h c - cdfDifference b h (negativeRoot b h) := by
  have hc : positiveRoot b h = c := by
    refine le_antisymm (positiveRoot_le_of_one_le hb hh hc0 hρ.ge) ?_
    by_contra hlt
    push Not at hlt
    linarith [one_lt_mixtureDensity_of_positiveRoot_lt hb hh hlt]
  have hab : a ≤ b := by
    have hmax := normalCDF_add_sub_sub_le hb.le (c - h)
    by_contra hlt
    push Not at hlt
    have := strictMono_normalCDF hlt
    linarith
  rw [← hc, ← mixtureDistance_eq_cdfDifference_roots hb hh]
  exact (minimalMixtureDistance_mono ha hab).trans (minimalMixtureDistance_le_abs hh.le)

theorem endpoint_bounds {a e D b h c p U : ℝ} (ha : 0 < a) (he : 2 * normalCDF a - 1 ≤ e)
    (hDa : D < minimalMixtureDistance a) (hb : b = (U - p) / 2) (hh : h = c - (p + U) / 2)
    (hU : normalCDF U = normalCDF p + e) (hpc : p < c) (hcU : c < U) (hc0 : 0 ≤ c)
    (hρ : 1 ≤ mixtureDensity b h c)
    (hV : cdfDifference b h c - cdfDifference b h (negativeRoot b h) ≤ D) :
    e / 2 - D < 1 - normalCDF c ∧ e / 2 - D ≤ (U - c) / 2 ∧
      e / 2 - D < 3 / 2 * (1 - normalCDF ((U - c) / 2)) ∧ c - p < 2 * c ∧
      log (2 - exp (-(e / 2 - D) ^ 2 / 2)) ≤ (c - p) * c ∧ 1 < mixtureDensity b h c := by
  have hbpos : 0 < b := by rw [hb]; linarith
  have hhb : |h| < b := by
    rw [hb, hh, abs_lt]
    constructor <;> linarith
  have hF := cdfDifference_eq_endpoints hb hh
  have hFc : cdfDifference b h c = normalCDF c - normalCDF p - e / 2 := by
    rw [hF, sub_self, zero_add, zero_add, hU]
    ring
  have hr0 := cdfDifference_negativeRoot_nonpos hbpos hhb
  have hle := cdfDifference_negativeRoot_le hbpos hhb
  have hDmin : minimalMixtureDistance a ≤ e / 2 := by
    have := minimalMixtureDistance_le_normalCDF ha
    linarith
  have hδ : 0 < e / 2 - D := by linarith
  have hU1 := normalCDF_lt_one U
  have hc12 : 1 / 2 ≤ normalCDF c := normalCDF_zero ▸ strictMono_normalCDF.monotone hc0
  have hb2 : e / 2 - D ≤ (U - c) / 2 := by
    have h1 := normalCDF_sub_le c U hcU.le
    have h2 : normalPDF 0 * (U - c) ≤ 1 / 2 * (U - c) :=
      mul_le_mul_of_nonneg_right normalPDF_zero_le_half (by linarith)
    linarith
  refine ⟨by linarith, hb2, ?_, ?_, ?_, ?_⟩
  · have hσ := hle (-((U - c) / 2))
    rw [hF (-((U - c) / 2)), show -((U - c) / 2) - c + U = (U - c) / 2 by ring,
      normalCDF_neg] at hσ
    linarith [normalCDF_nonneg (-((U - c) / 2) - c + p)]
  · have h1 := positiveRoot_le_of_one_le hbpos hhb hc0 hρ
    have h2 := half_lt_positiveRoot hbpos hhb
    have h3 : h + b = c - p := by rw [hb, hh]; ring
    linarith
  · rw [mixtureDensity_eq_endpoints hb hh] at hρ
    have hUc : e / 2 - D ≤ U - c := by linarith
    have hv : (e / 2 - D) ^ 2 ≤ (c - U) ^ 2 := by
      have h := mul_le_mul hUc hUc hδ.le (by linarith)
      nlinarith [h]
    have h1 : exp ((c - U) * c - (c - U) ^ 2 / 2) ≤ exp (-(e / 2 - D) ^ 2 / 2) :=
      exp_le_exp.2 (by nlinarith [mul_nonneg (sub_nonneg.2 hcU.le) hc0, hv])
    have h2 : exp (-(e / 2 - D) ^ 2 / 2) < 1 := exp_lt_one_iff.2 (by nlinarith)
    have h3 : 2 - exp (-(e / 2 - D) ^ 2 / 2) ≤ exp ((c - p) * c - (c - p) ^ 2 / 2) := by
      linarith
    have h4 := (log_le_iff_le_exp (by linarith)).2 h3
    nlinarith [sq_nonneg (c - p)]
  · rcases hρ.lt_or_eq with hρ' | hρ'
    · exact hρ'
    · have hcu : c - h + b = U := by rw [hb, hh]; ring
      have hcp : c - h - b = p := by rw [hb, hh]; ring
      have he' : 2 * normalCDF a - 1 ≤ normalCDF (c - h + b) - normalCDF (c - h - b) := by
        rw [hcu, hcp, hU]
        linarith
      have := minimalMixtureDistance_le_of_eq_one ha hbpos hhb he' hc0 hρ'.symm
      linarith

end B0142
