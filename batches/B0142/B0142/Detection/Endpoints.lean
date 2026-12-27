module

public import B0142.Detection.Distribution
public import B0142.OneDim.NormalInverse

@[expose] public section

namespace B0142

open Real Set Filter Topology

noncomputable def upperEndpoint (e p : ℝ) : ℝ := normalQuantile (normalCDF p + e)

theorem normalCDF_add_mem_Ioo {e p : ℝ} (he : 0 ≤ e) (hp : normalCDF p + e < 1) :
    normalCDF p + e ∈ Ioo 0 1 :=
  ⟨by linarith [normalCDF_pos p], hp⟩

theorem normalCDF_upperEndpoint {e p : ℝ} (he : 0 ≤ e) (hp : normalCDF p + e < 1) :
    normalCDF (upperEndpoint e p) = normalCDF p + e :=
  normalCDF_normalQuantile (normalCDF_add_mem_Ioo he hp)

theorem upperEndpoint_sub (p y : ℝ) : upperEndpoint (normalCDF y - normalCDF p) p = y := by
  rw [upperEndpoint, add_sub_cancel, normalQuantile_normalCDF]

theorem continuousAt_upperEndpoint {e p : ℝ} (he : 0 ≤ e) (hp : normalCDF p + e < 1) :
    ContinuousAt (upperEndpoint e) p :=
  ContinuousAt.comp (f := fun p ↦ normalCDF p + e)
    (continuousAt_normalQuantile (normalCDF_add_mem_Ioo he hp))
    (continuous_normalCDF.add continuous_const).continuousAt

theorem hasDerivAt_upperEndpoint {e p : ℝ} (he : 0 ≤ e) (hp : normalCDF p + e < 1) :
    HasDerivAt (upperEndpoint e) (normalPDF p / normalPDF (upperEndpoint e p)) p := by
  have := (hasDerivAt_normalQuantile (normalCDF_add_mem_Ioo he hp)).comp p
    ((hasDerivAt_normalCDF p).add_const e)
  exact this.congr_deriv (by unfold upperEndpoint; rw [div_eq_inv_mul])

theorem hasDerivAt_normalCDF_add_upperEndpoint {e p τ : ℝ} (he : 0 ≤ e)
    (hp : normalCDF (p + τ) + e < 1) (k : ℝ) :
    HasDerivAt (fun τ ↦ normalCDF (k + upperEndpoint e (p + τ)))
      (normalPDF (k + upperEndpoint e (p + τ)) *
        (normalPDF (p + τ) / normalPDF (upperEndpoint e (p + τ)))) τ := by
  have h1 := (hasDerivAt_upperEndpoint he hp).comp τ ((hasDerivAt_id τ).const_add p)
  have h2 := (hasDerivAt_normalCDF (k + upperEndpoint e (p + τ))).comp τ (h1.const_add k)
  exact h2.congr_deriv (by simp only [mul_one])

theorem cdfDifference_eq_endpoints {b h c p U : ℝ} (hb : b = (U - p) / 2)
    (hh : h = c - (p + U) / 2) (x : ℝ) :
    cdfDifference b h x = normalCDF x - 2⁻¹ * (normalCDF (x - c + p) + normalCDF (x - c + U)) := by
  subst hb hh
  unfold cdfDifference
  rw [show x - (c - (p + U) / 2 + (U - p) / 2) = x - c + p by ring,
    show x - (c - (p + U) / 2 - (U - p) / 2) = x - c + U by ring]

theorem mixtureDensity_eq_endpoints {b h c p U : ℝ} (hb : b = (U - p) / 2)
    (hh : h = c - (p + U) / 2) (x : ℝ) :
    mixtureDensity b h x =
      2⁻¹ * (exp ((c - p) * x - (c - p) ^ 2 / 2) + exp ((c - U) * x - (c - U) ^ 2 / 2)) := by
  subst hb hh
  unfold mixtureDensity
  rw [show c - (p + U) / 2 + (U - p) / 2 = c - p by ring,
    show c - (p + U) / 2 - (U - p) / 2 = c - U by ring]

theorem normalPDF_mul_mixtureDensity_endpoints {b h c p U : ℝ} (hb : b = (U - p) / 2)
    (hh : h = c - (p + U) / 2) (x : ℝ) :
    normalPDF x * mixtureDensity b h x =
      2⁻¹ * (normalPDF (x - c + p) + normalPDF (x - c + U)) := by
  rw [normalPDF_mul_mixtureDensity, hb, hh,
    show x - (c - (p + U) / 2 + (U - p) / 2) = x - c + p by ring,
    show x - (c - (p + U) / 2 - (U - p) / 2) = x - c + U by ring]

end B0142
