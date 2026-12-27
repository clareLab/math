module

public import B0142.Detection.RightRegion

@[expose] public section

namespace B0142

open Real Set Filter Topology

theorem hasDerivAt_cdfDifference_endpoints {C P Q : ℝ → ℝ} {C' P' Q' τ : ℝ}
    (hC : HasDerivAt C C' τ) (hP : HasDerivAt P P' τ) (hQ : HasDerivAt Q Q' τ) (σ : ℝ) :
    HasDerivAt (fun τ ↦ cdfDifference ((Q τ - P τ) / 2) (C τ - (P τ + Q τ) / 2) σ)
      (-(2⁻¹ * (normalPDF (σ - C τ + P τ) * (P' - C') +
        normalPDF (σ - C τ + Q τ) * (Q' - C')))) τ := by
  have e : (fun τ ↦ cdfDifference ((Q τ - P τ) / 2) (C τ - (P τ + Q τ) / 2) σ) =
      fun τ ↦ normalCDF σ - 2⁻¹ * ((normalCDF ∘ fun τ ↦ σ - C τ + P τ) τ +
        (normalCDF ∘ fun τ ↦ σ - C τ + Q τ) τ) :=
    funext fun τ ↦ cdfDifference_eq_endpoints (c := C τ) (p := P τ) (U := Q τ) rfl rfl σ
  rw [e]
  have h1 := (hasDerivAt_normalCDF (σ - C τ + P τ)).comp τ ((hC.const_sub σ).add hP)
  have h2 := (hasDerivAt_normalCDF (σ - C τ + Q τ)).comp τ ((hC.const_sub σ).add hQ)
  have h3 := (hasDerivAt_const τ (normalCDF σ)).sub ((h1.add h2).const_mul 2⁻¹)
  convert h3 using 1
  ring

theorem hasDerivAt_cdfDifference_endpoints_center {C P Q : ℝ → ℝ} {C' P' Q' τ : ℝ}
    (hC : HasDerivAt C C' τ) (hP : HasDerivAt P P' τ) (hQ : HasDerivAt Q Q' τ) :
    HasDerivAt (fun τ ↦ cdfDifference ((Q τ - P τ) / 2) (C τ - (P τ + Q τ) / 2) (C τ))
      (normalPDF (C τ) * C' - 2⁻¹ * (normalPDF (P τ) * P' + normalPDF (Q τ) * Q')) τ := by
  have e : (fun τ ↦ cdfDifference ((Q τ - P τ) / 2) (C τ - (P τ + Q τ) / 2) (C τ)) =
      fun τ ↦ (normalCDF ∘ C) τ - 2⁻¹ * ((normalCDF ∘ P) τ + (normalCDF ∘ Q) τ) := by
    funext τ
    rw [cdfDifference_eq_endpoints (c := C τ) (p := P τ) (U := Q τ) rfl rfl, sub_self, zero_add,
      zero_add]
    rfl
  rw [e]
  have h1 := (hasDerivAt_normalCDF (P τ)).comp τ hP
  have h2 := (hasDerivAt_normalCDF (Q τ)).comp τ hQ
  exact ((hasDerivAt_normalCDF (C τ)).comp τ hC).sub ((h1.add h2).const_mul 2⁻¹)

theorem endpoint_stationary {C P Q C' P' Q' : ℝ → ℝ}
    (hmin : IsLocalMin (fun τ ↦
      cdfDifference ((Q τ - P τ) / 2) (C τ - (P τ + Q τ) / 2) (C τ) -
        cdfDifference ((Q τ - P τ) / 2) (C τ - (P τ + Q τ) / 2)
          (negativeRoot ((Q τ - P τ) / 2) (C τ - (P τ + Q τ) / 2))) 0)
    (hd : ∀ᶠ τ in 𝓝 0, HasDerivAt C (C' τ) τ ∧ HasDerivAt P (P' τ) τ ∧ HasDerivAt Q (Q' τ) τ)
    (hC : ContinuousAt C 0) (hP : ContinuousAt P 0) (hQ : ContinuousAt Q 0)
    (hC' : ContinuousAt C' 0) (hP' : ContinuousAt P' 0) (hQ' : ContinuousAt Q' 0)
    (hPC : P 0 < C 0) (hCQ : C 0 < Q 0) :
    normalPDF (C 0) * C' 0 - 2⁻¹ * (normalPDF (P 0) * P' 0 + normalPDF (Q 0) * Q' 0) +
      2⁻¹ * (normalPDF (negativeRoot ((Q 0 - P 0) / 2) (C 0 - (P 0 + Q 0) / 2) - C 0 + P 0) *
          (P' 0 - C' 0) +
        normalPDF (negativeRoot ((Q 0 - P 0) / 2) (C 0 - (P 0 + Q 0) / 2) - C 0 + Q 0) *
          (Q' 0 - C' 0)) = 0 := by
  have hb : 0 < (Q 0 - P 0) / 2 := by linarith
  have hh : |C 0 - (P 0 + Q 0) / 2| < (Q 0 - P 0) / 2 := by
    rw [abs_lt]
    constructor <;> linarith
  have hs : ContinuousAt (fun τ ↦ negativeRoot ((Q τ - P τ) / 2) (C τ - (P τ + Q τ) / 2)) 0 := by
    have h1 : ContinuousAt (fun τ ↦ ((Q τ - P τ) / 2, C τ - (P τ + Q τ) / 2)) 0 :=
      ((hQ.sub hP).div_const 2).prodMk (hC.sub ((hP.add hQ).div_const 2))
    exact ContinuousAt.comp (f := fun τ ↦ ((Q τ - P τ) / 2, C τ - (P τ + Q τ) / 2))
      (continuousAt_negativeRoot hb hh) h1
  set s := fun τ ↦ negativeRoot ((Q τ - P τ) / 2) (C τ - (P τ + Q τ) / 2) with hs_def
  have hC1 : ContinuousAt (fun q : ℝ × ℝ ↦ C q.1) (0, s 0) :=
    ContinuousAt.comp (g := C) (f := Prod.fst) (x := ((0 : ℝ), s 0)) hC continuousAt_fst
  have hP1 : ContinuousAt (fun q : ℝ × ℝ ↦ P q.1) (0, s 0) :=
    ContinuousAt.comp (g := P) (f := Prod.fst) (x := ((0 : ℝ), s 0)) hP continuousAt_fst
  have hQ1 : ContinuousAt (fun q : ℝ × ℝ ↦ Q q.1) (0, s 0) :=
    ContinuousAt.comp (g := Q) (f := Prod.fst) (x := ((0 : ℝ), s 0)) hQ continuousAt_fst
  have hC'1 : ContinuousAt (fun q : ℝ × ℝ ↦ C' q.1) (0, s 0) :=
    ContinuousAt.comp (g := C') (f := Prod.fst) (x := ((0 : ℝ), s 0)) hC' continuousAt_fst
  have hP'1 : ContinuousAt (fun q : ℝ × ℝ ↦ P' q.1) (0, s 0) :=
    ContinuousAt.comp (g := P') (f := Prod.fst) (x := ((0 : ℝ), s 0)) hP' continuousAt_fst
  have hQ'1 : ContinuousAt (fun q : ℝ × ℝ ↦ Q' q.1) (0, s 0) :=
    ContinuousAt.comp (g := Q') (f := Prod.fst) (x := ((0 : ℝ), s 0)) hQ' continuousAt_fst
  have hφ := continuous_normalPDF
  refine eq_zero_of_isLocalMin_max
    (g := fun τ σ ↦ cdfDifference ((Q τ - P τ) / 2) (C τ - (P τ + Q τ) / 2) (C τ) -
      cdfDifference ((Q τ - P τ) / 2) (C τ - (P τ + Q τ) / 2) σ)
    (g' := fun τ σ ↦ normalPDF (C τ) * C' τ - 2⁻¹ * (normalPDF (P τ) * P' τ +
      normalPDF (Q τ) * Q' τ) + 2⁻¹ * (normalPDF (σ - C τ + P τ) * (P' τ - C' τ) +
        normalPDF (σ - C τ + Q τ) * (Q' τ - C' τ))) (s := s) hmin ?_ hs ?_ ?_
  · intro σ
    have := cdfDifference_negativeRoot_le hb hh σ
    simp only [hs_def]
    linarith
  · filter_upwards [hd] with τ ⟨h1, h2, h3⟩ σ
    exact ((hasDerivAt_cdfDifference_endpoints_center h1 h2 h3).sub
      (hasDerivAt_cdfDifference_endpoints h1 h2 h3 σ)).congr_deriv (by ring)
  · fun_prop

end B0142
