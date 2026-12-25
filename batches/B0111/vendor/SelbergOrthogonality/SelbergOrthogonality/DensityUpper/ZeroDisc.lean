module

public import SelbergOrthogonality.OscillationStrip
public import SelbergOrthogonality.GlobalLog
public import Mathlib.Analysis.Complex.JensenFormula
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

noncomputable section
open Real Filter Set Metric MeromorphicOn
namespace Selberg

theorem GlobalEuler.norm_lower {a : Coeff} (h : GlobalEuler a) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s : ℂ, 2 ≤ s.re → Real.exp (-K) ≤ ‖LSeries a s‖ := by
  obtain ⟨θ, C, b, -, -, -, hs⟩ := h
  have h2 : Summable (fun i => ‖logTerm b 2 i‖) :=
    summable_norm_iff.mpr (hs 2 (by norm_num)).1
  refine ⟨∑' i, ‖logTerm b 2 i‖, tsum_nonneg fun _ => norm_nonneg _, fun s hs2 => ?_⟩
  obtain ⟨hsum, heq⟩ := hs s (by linarith)
  have hle : ∀ i, ‖logTerm b s i‖ ≤ ‖logTerm b 2 i‖ := by
    rintro ⟨p, j⟩
    have hp := p.property
    have hpow : (p.val:ℝ) ^ (-s.re) ≤ (p.val:ℝ) ^ (-(2:ℂ).re) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_lt.le)
        (by simp only [Complex.re_ofNat]; linarith)
    simp only [logTerm, norm_mul, norm_pow, prime_power_norm hp]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hpow _) (norm_nonneg _)
  rw [heq, Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  have hsn : Summable (fun i => ‖logTerm b s i‖) := summable_norm_iff.mpr hsum
  have h3 := norm_tsum_le_tsum_norm hsn
  have h4 := hsn.tsum_le_tsum hle h2
  have h5 := neg_le_of_abs_le (Complex.abs_re_le_norm (∑' i, logTerm b s i))
  linarith

theorem Continuation.norm_lower {a : Coeff} {A : Archimedean} {m : ℕ} {g : ℂ → ℂ}
    (h : Continuation a A m g) (he : GlobalEuler a) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s : ℂ, 2 ≤ s.re → Real.exp (-K) ≤ ‖g s‖ := by
  obtain ⟨K, hK, hb⟩ := he.norm_lower
  refine ⟨K, hK, fun s hs => ?_⟩
  have hL := (h.series s (by linarith)).LSeries_eq
  have h1 : 1 ≤ ‖s - 1‖ := le_trans (by simp; linarith) (Complex.re_le_norm (s - 1))
  have hne : (s - 1) ^ m ≠ 0 := pow_ne_zero _ (norm_pos_iff.mp (by linarith))
  have hg : g s = LSeries a s * (s - 1) ^ m := by rw [hL, div_mul_cancel₀ _ hne]
  rw [hg, norm_mul, norm_pow]
  calc Real.exp (-K) ≤ ‖LSeries a s‖ := hb s hs
    _ = ‖LSeries a s‖ * 1 := (mul_one _).symm
    _ ≤ ‖LSeries a s‖ * ‖s - 1‖ ^ m := by gcongr; exact one_le_pow₀ h1

theorem Continuation.ne_zero_right {a : Coeff} {A : Archimedean} {m : ℕ} {g : ℂ → ℂ}
    (h : Continuation a A m g) (he : GlobalEuler a) {s : ℂ} (hs : 1 < s.re) : g s ≠ 0 := by
  obtain ⟨θ, C, b, -, -, -, hb⟩ := he
  have hL := (h.series s hs).LSeries_eq
  intro h0
  rw [h0, zero_div, (hb s hs).2] at hL
  exact Complex.exp_ne_zero _ hL

theorem divisor_eq_orderNat {g : ℂ → ℂ} {U : Set ℂ} (hg : AnalyticOnNhd ℂ g U) {u : ℂ}
    (hu : u ∈ U) : MeromorphicOn.divisor g U u = (analyticOrderNatAt g u : ℤ) := by
  rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hg hu, analyticOrderNatAt]
  cases analyticOrderAt g u <;> simp

theorem Continuation.zeros_disc {a : Coeff} {A : Archimedean} {m : ℕ} {g : ℂ → ℂ}
    (h : Continuation a A m g) (ha : a 1 = 1) (he : GlobalEuler a) :
    ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ,
      ((∑ᶠ u, MeromorphicOn.divisor g (closedBall ((2 : ℂ) + t * Complex.I) 2) u : ℤ) : ℝ) ≤
        K * Real.log (4 + |t|) := by
  obtain ⟨K₀, hK₀, hlow⟩ := h.norm_lower he
  obtain ⟨C, hC, k, hup⟩ := h.regularized_polynomial_on_strip ha (-1) 5
  have hl : Real.log (3 / 2) > 0 := Real.log_pos (by norm_num)
  refine ⟨(Real.log (C + 1) + k + K₀ + 1) / Real.log (3 / 2), by
    have := Real.log_nonneg (show (1:ℝ) ≤ C + 1 by linarith); positivity, fun t => ?_⟩
  set c : ℂ := (2 : ℂ) + t * Complex.I
  have hc : c.re = 2 := by simp [c]
  have hcim : c.im = t := by simp [c]
  have h4 : (1 : ℝ) ≤ Real.log (4 + |t|) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_d9
    linarith [abs_nonneg t]
  set M : ℝ := (C + 1) * (4 + |t|) ^ k
  have hM : 1 ≤ M := one_le_mul_of_one_le_of_one_le (by linarith)
    (one_le_pow₀ (by linarith [abs_nonneg t]))
  have han : AnalyticOnNhd ℂ g (closedBall c |(3 : ℝ)|) := fun z _ => h.entire.analyticAt z
  have hgc : Real.exp (-K₀) ≤ ‖g c‖ := hlow c (by rw [hc])
  have hgc0 : g c ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (Real.exp_pos _) hgc)
  have hbound : ∀ z ∈ sphere c |(3 : ℝ)|, ‖g z‖ ≤ M := by
    intro z hz
    rw [mem_sphere, abs_of_pos (by norm_num : (0:ℝ) < 3), dist_eq_norm] at hz
    have hre := Complex.abs_re_le_norm (z - c)
    have him := Complex.abs_im_le_norm (z - c)
    rw [hz, Complex.sub_re, hc] at hre
    rw [hz, Complex.sub_im, hcim] at him
    have hzre1 : -1 ≤ z.re := by linarith [abs_le.mp hre]
    have hzre2 : z.re ≤ 5 := by linarith [abs_le.mp hre]
    have hzim : 1 + |z.im| ≤ 4 + |t| := by
      have := abs_sub_abs_le_abs_sub z.im t
      linarith
    calc ‖g z‖ ≤ C * (1 + |z.im|) ^ k := hup z hzre1 hzre2
      _ ≤ (C + 1) * (4 + |t|) ^ k := by
        gcongr
        · linarith
  have hJ := han.sum_divisor_le (r := 2) (R := 3) (by norm_num) (by norm_num) hM hgc0 hbound
  rw [abs_of_pos (by norm_num : (0:ℝ) < 2)] at hJ
  refine hJ.trans ?_
  rw [div_le_iff₀ hl, show (Real.log (C + 1) + k + K₀ + 1) / Real.log (3 / 2) * Real.log (4 + |t|) *
      Real.log (3 / 2) = (Real.log (C + 1) + k + K₀ + 1) * Real.log (4 + |t|) by field_simp]
  have hMpos : 0 < M := by linarith
  rw [Real.log_div hMpos.ne' (norm_pos_iff.mpr hgc0).ne']
  have hlg : -K₀ ≤ Real.log ‖g c‖ := by
    rw [← Real.log_exp (-K₀)]
    exact Real.log_le_log (Real.exp_pos _) hgc
  have hlM : Real.log M = Real.log (C + 1) + k * Real.log (4 + |t|) := by
    rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]
  have hC1 : 0 ≤ Real.log (C + 1) := Real.log_nonneg (by linarith)
  nlinarith

end Selberg
