module

public import SelbergOrthogonality.OffLine.MeanBig

@[expose] public section

noncomputable section

open Finset MeasureTheory Real Set Filter

namespace Selberg

theorem eventually_rpow_contra {c C κ δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (h : ∀ᶠ T : ℝ in atTop, c * T^κ ≤ C * T^(κ - δ)) : False := by
  have ht := (tendsto_rpow_neg_atTop hδ).const_mul C
  rw [mul_zero] at ht
  have hev := ht.eventually (eventually_lt_nhds hc)
  obtain ⟨T, hT1, hT2, hT3⟩ := (h.and (hev.and (eventually_gt_atTop 0))).exists
  have he : T^(κ - δ) = T^κ * T^(-δ) := by rw [← rpow_add hT3]; ring_nf
  rw [he] at hT1
  have hk : 0 < T^κ := rpow_pos_of_pos hT3 κ
  nlinarith

theorem half_lt_strip {d : ℕ} (hd : 5 ≤ d) : (1/2 : ℝ) < 1 - 1/(d:ℝ) - tau d := by
  have hdR : (5:ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨hτ₀, hτ₁⟩ := tau_bounds hd
  have h1 : 1/(d:ℝ) ≤ 1/5 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hdR
  have h2 : tau d ≤ 1/400 := by nlinarith
  linarith

theorem signedMean_ne_one {d τ : ℝ} (hS : SignedMean (1 : Coeff) d τ) : False := by
  obtain ⟨ψ, β, c, -, hsupp, hc, hev⟩ := hS
  obtain ⟨Z, hZ, hZ1⟩ := (hev.and (eventually_gt_atTop 1)).exists
  have hsum : (∑' n : ℕ, (1 : Coeff) n * signedWindow d β ψ Z n) = signedWindow d β ψ Z 1 := by
    rw [tsum_eq_single 1 (fun n hn => by simp [ArithmeticFunction.one_apply_ne hn])]
    simp
  have hψ : ψ Z⁻¹ = 0 := by
    refine Function.notMem_support.mp (fun h => ?_)
    have := (hsupp (subset_tsupport ψ h)).1
    rw [← one_div, lt_div_iff₀ (by linarith), one_mul] at this
    linarith
  rw [hsum] at hZ
  simp [signedWindow, hψ] at hZ
  have : 0 < c * Z^(1-τ) := mul_pos hc (rpow_pos_of_pos (by linarith) _)
  linarith

theorem Continuation.primitive_of_signed {a : Coeff} (hSa : SelbergClass a) {A : Archimedean}
    {g : ℂ → ℂ} (h : Continuation a A 0 g) {d : ℕ} (hd : 5 ≤ d) (hA : A.degree = d)
    (hM : SignedMean a d (tau d)) : PrimitiveFunction a ∧ ¬ Lindelof a := by
  have ⟨ha1, hR, _, _⟩ := hSa
  have hdR : (5:ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨hτ₀, hτ₁⟩ := tau_bounds hd
  obtain ⟨c, hc, hev⟩ := h.meanbig ha1 hR hd hA hM le_rfl (half_lt_strip hd)
  have hv (s : ℂ) : value 0 g s = g s := by simp [value]
  set κ := 1/2 + (d:ℝ)/2 * (1 - tau d - 1/2) with hκ
  have hcont : Continuous (fun t : ℝ => ‖g (line (1/2) t)‖) :=
    (h.entire.continuous.comp (continuous_line (1/2))).norm
  refine ⟨⟨hSa, ?_, ?_⟩, ?_⟩
  · rintro rfl
    exact signedMean_ne_one hM
  · intro b c' hb hc' hbc
    by_contra hne
    rw [not_or] at hne
    set δ := (1/4 - (d:ℝ) * tau d / 2)/2 with hδ
    have hδ0 : 0 < δ := by rw [hδ]; linarith
    obtain ⟨C, hC⟩ := h.rd_moments_product hb hc' hne.1 hne.2 hbc (by rw [hA]; linarith) hδ0
    apply eventually_rpow_contra hc hδ0 (C := C)
    filter_upwards [hev, eventually_ge_atTop (2:ℝ)] with T hT hT2
    refine hT.trans ?_
    have hsub : ∫ t in (11*T/10)..(19*T/10), ‖g (line (1/2) t)‖ ≤
        ∫ t in T..2*T, ‖g (line (1/2) t)‖ :=
      intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
        (Eventually.of_forall fun _ => norm_nonneg _) (hcont.intervalIntegrable _ _)
    refine hsub.trans ?_
    have := hC T hT2
    simp only [hv] at this
    refine this.trans_eq ?_
    rw [hA]
    congr 2
    rw [hδ, hκ]
    ring
  · rintro ⟨A', m', g', h', hL⟩
    set ε := (κ - 1)/2 with hε
    have hκ1 : 1 < κ := by rw [hκ]; nlinarith
    have hε0 : 0 < ε := by rw [hε]; linarith
    obtain ⟨C, hC⟩ := hL ε hε0
    have hb (t : ℝ) : ‖g (line (1/2) t)‖ ≤ |C| * (2+|t|)^ε := by
      have he := value_eq_of_series h.entire h'.entire h.series h'.series
        (s := line (1/2) t) (fun h1 => by
          have := congrArg Complex.re h1
          norm_num at this)
      rw [hv] at he
      rw [he]
      have hl : line (1/2) t = 1/2 + t * Complex.I := by unfold line; push_cast; ring
      unfold value
      rw [hl]
      exact (hC t).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
    apply eventually_rpow_contra hc hε0 (C := |C| * (4/5) * 4^ε)
    filter_upwards [hev, eventually_ge_atTop (1:ℝ)] with T hT hT1
    refine hT.trans ?_
    have hT0 : 0 < T := by linarith
    have hmono : ∫ t in (11*T/10)..(19*T/10), ‖g (line (1/2) t)‖ ≤
        ∫ t in (11*T/10)..(19*T/10), |C| * (4*T)^ε :=
      intervalIntegral.integral_mono_on (by linarith) (hcont.intervalIntegrable _ _)
        intervalIntegrable_const (fun t ht => (hb t).trans (mul_le_mul_of_nonneg_left
          (rpow_le_rpow (by positivity) (by rw [abs_of_pos (by linarith [ht.1])]; linarith [ht.2])
            hε0.le) (abs_nonneg C)))
    refine hmono.trans_eq ?_
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_rpow (by norm_num) hT0.le,
      show κ - ε = 1 + ε by rw [hε]; ring, rpow_add hT0, rpow_one]
    ring

end Selberg
