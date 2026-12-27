module

public import SelbergOrthogonality.RadialEuler.ZetaLindelof.Analytic
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Analysis.Real.Pi.Bounds
public import PrimeNumberTheoremAnd.Mathlib.NumberTheory.LSeries.RiemannZetaConvexity

@[expose] public section

noncomputable section

open Complex Metric Set

namespace Selberg.RadialEuler.ZetaLindelof

theorem norm_riemannZeta_sub_one_le {s : ℂ} (hs : 2 ≤ s.re) :
    ‖riemannZeta s - 1‖ ≤ Real.pi ^ 2 / 6 - 1 := by
  have hs1 : 1 < s.re := by linarith
  have hs0 : s ≠ 0 := by
    rintro rfl
    norm_num at hs
  have hc : HasSum (fun n : ℕ ↦ 1 / (n : ℂ) ^ s) (riemannZeta s) := by
    rw [zeta_eq_tsum_one_div_nat_cpow hs1]
    exact (Complex.summable_one_div_nat_cpow.mpr hs1).hasSum
  have hc2 : HasSum (fun n : ℕ ↦ 1 / ((n + 2 : ℕ) : ℂ) ^ s) (riemannZeta s - 1) := by
    convert (hasSum_nat_add_iff' 2).mpr hc using 2
    simp [Finset.sum_range_succ, Complex.zero_cpow hs0]
  have hr2 : HasSum (fun n : ℕ ↦ 1 / ((n + 2 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 6 - 1) := by
    convert (hasSum_nat_add_iff' 2).mpr hasSum_zeta_two using 2
    simp [Finset.sum_range_succ]
  refine hc2.norm_le_of_bounded hr2 fun n ↦ ?_
  have hn : 0 < n + 2 := by omega
  rw [norm_div, norm_one, Complex.norm_natCast_cpow_of_pos hn]
  have h1 : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 2)
  have h2 : ((n + 2 : ℕ) : ℝ) ^ (2 : ℕ) ≤ ((n + 2 : ℕ) : ℝ) ^ s.re := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le h1 (by simpa using hs)
  exact one_div_le_one_div_of_le (by positivity) h2

theorem norm_riemannZeta_sub_one_le_two_thirds {s : ℂ} (hs : 2 ≤ s.re) :
    ‖riemannZeta s - 1‖ ≤ 2 / 3 := by
  refine (norm_riemannZeta_sub_one_le hs).trans ?_
  have h := Real.pi_lt_d2
  have h0 := Real.pi_pos
  nlinarith

theorem norm_riemannZeta_le_two {s : ℂ} (hs : 2 ≤ s.re) : ‖riemannZeta s‖ ≤ 2 := by
  have h := norm_riemannZeta_sub_one_le_two_thirds hs
  have h' := norm_sub_norm_le (riemannZeta s) 1
  rw [norm_one] at h'
  linarith

theorem one_third_le_norm_riemannZeta {s : ℂ} (hs : 2 ≤ s.re) : 1 / 3 ≤ ‖riemannZeta s‖ := by
  have h := norm_riemannZeta_sub_one_le_two_thirds hs
  have h' := norm_sub_norm_le 1 (riemannZeta s)
  rw [norm_one, norm_sub_rev] at h'
  linarith

theorem riemannZeta_ne_zero_of_RH (hRH : RiemannHypothesis) {s : ℂ} (hs : 1 / 2 < s.re)
    (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  intro h0
  have h := hRH s h0 (by
    rintro ⟨n, hn⟩
    have := congrArg Complex.re hn
    simp at this
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith) hs1
  linarith

theorem abs_log_le_log_three {x : ℝ} (h1 : 1 / 3 ≤ x) (h2 : x ≤ 2) :
    |Real.log x| ≤ Real.log 3 := by
  have hx : 0 < x := by linarith
  rw [abs_le]
  constructor
  · have := Real.log_le_log (by norm_num) h1
    rw [one_div, Real.log_inv] at this
    linarith
  · exact (Real.log_le_log hx h2).trans (Real.log_le_log (by norm_num) (by norm_num))

theorem log_norm_bound (hRH : RiemannHypothesis) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    {ε : ℝ} (hε : 0 < ε) : ∃ A : ℝ, ∀ s : ℂ, 1 / 2 + δ ≤ s.re → s.re ≤ 2 → 5 ≤ |s.im| →
      |Real.log ‖riemannZeta s‖| ≤ A + ε * Real.log |s.im| := by
  set R : ℝ := 5 / 2 - δ / 2 with hR
  set r₃ : ℝ := 5 / 2 - 3 * δ / 4 with hr₃
  set K : ℝ := 2 * r₃ / (R - r₃) with hK
  set ρ : ℝ := (5 / 2 - δ) / r₃ with hρ
  have hr₃pos : 0 < r₃ := by rw [hr₃]; linarith
  have hRr : R - r₃ = δ / 4 := by rw [hR, hr₃]; ring
  have hr₃R : r₃ < R := by linarith
  have hRpos : 0 < R := by linarith
  have hKpos : 0 < K := by rw [hK, hRr]; positivity
  have hρ1 : ρ < 1 := by rw [hρ, div_lt_one hr₃pos]; linarith
  obtain ⟨p, hp⟩ := exists_pow_lt_of_lt_one (div_pos hε hKpos) hρ1
  have hKp : K * ρ ^ p ≤ ε := by
    have := (lt_div_iff₀ hKpos).mp hp
    linarith [mul_comm K (ρ ^ p)]
  refine ⟨2 * Real.log 6 * 5 ^ p + ε * Real.log 15 + Real.log 3, fun s hs1 hs2 hs3 ↦ ?_⟩
  set t : ℝ := s.im with ht
  set c : ℂ := 3 + (t : ℂ) * I with hc
  have hc_re : c.re = 3 := by simp [hc]
  have hmem : ∀ z ∈ ball c R, 3 - R < z.re ∧ |z.im - t| < R := by
    intro z hz
    rw [mem_ball, dist_eq_norm] at hz
    have h1 := (abs_re_le_norm (z - c)).trans_lt hz
    have h2 := (abs_im_le_norm (z - c)).trans_lt hz
    have e1 : (z - c).re = z.re - 3 := by simp [hc]
    have e2 : (z - c).im = z.im - t := by simp [hc]
    rw [e1] at h1
    rw [e2] at h2
    exact ⟨by linarith [(abs_lt.mp h1).1], h2⟩
  have him : ∀ z ∈ ball c R, 5 / 2 ≤ |z.im| ∧ |z.im| ≤ |t| + 5 / 2 := by
    intro z hz
    have h := (hmem z hz).2
    have a1 := abs_sub_abs_le_abs_sub t z.im
    have a2 := abs_sub_abs_le_abs_sub z.im t
    rw [abs_sub_comm] at a1
    constructor <;> linarith
  have hne1 : ∀ z ∈ ball c R, z ≠ 1 := by
    rintro z hz rfl
    have := (him 1 hz).1
    simp at this
    linarith
  have hdiff : DifferentiableOn ℂ riemannZeta (ball c R) := fun z hz ↦
    (differentiableAt_riemannZeta (hne1 z hz)).differentiableWithinAt
  have hne : ∀ z ∈ ball c R, riemannZeta z ≠ 0 := fun z hz ↦
    riemannZeta_ne_zero_of_RH hRH (by linarith [(hmem z hz).1]) (hne1 z hz)
  obtain ⟨g, hgd, hgre⟩ := exists_log_ball hRpos hdiff hne
  have hcB : c ∈ ball c R := mem_ball_self hRpos
  have hc2 : 2 ≤ c.re := by rw [hc_re]; norm_num
  have hlogc : |Real.log ‖riemannZeta c‖| ≤ Real.log 3 :=
    abs_log_le_log_three (one_third_le_norm_riemannZeta hc2) (norm_riemannZeta_le_two hc2)
  set h : ℂ → ℂ := fun z ↦ g z - g c with hh
  have hd : DifferentiableOn ℂ h (ball c R) := hgd.sub_const _
  have hh0 : h c = 0 := by simp [hh]
  have hhre : ∀ z ∈ ball c R, (h z).re = Real.log ‖riemannZeta z‖ - Real.log ‖riemannZeta c‖ := by
    intro z hz
    simp only [hh, sub_re, hgre z hz, hgre c hcB]
  have ht5 : 5 ≤ |t| := hs3
  have hbound : ∀ z ∈ ball c R, ‖riemannZeta z‖ ≤ 5 * |t| := by
    intro z hz
    by_cases hz3 : z.re < 3
    · have hre : z.re ∈ Ico (1 / 2 : ℝ) 3 := ⟨by linarith [(hmem z hz).1], hz3⟩
      have h1 := norm_riemannZeta_lt_linear_im_on_strip z hre (by linarith [(him z hz).1])
      linarith [(him z hz).2]
    · exact (norm_riemannZeta_le_two (by linarith)).trans (by linarith)
  set M : ℝ := Real.log 15 + Real.log |t| with hM
  have hlogt : 0 < Real.log |t| := Real.log_pos (by linarith)
  have hMpos : 0 < M := by
    have : 0 < Real.log 15 := Real.log_pos (by norm_num)
    linarith
  have hre_big : ∀ z ∈ ball c R, (h z).re ≤ M := by
    intro z hz
    rw [hhre z hz]
    have h1 : Real.log ‖riemannZeta z‖ ≤ Real.log (5 * |t|) :=
      Real.log_le_log (norm_pos_iff.mpr (hne z hz)) (hbound z hz)
    have h2 : Real.log (5 * |t|) = Real.log 5 + Real.log |t| :=
      Real.log_mul (by norm_num) (by positivity)
    have h3 : Real.log 15 = Real.log 5 + Real.log 3 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    have h4 := neg_le_abs (Real.log ‖riemannZeta c‖)
    linarith
  have hbig : ∀ w, ‖w - c‖ = r₃ → ‖h w‖ ≤ K * M := by
    intro w hw
    have hwc : w ∈ closedBall c r₃ := by rw [mem_closedBall, dist_eq_norm, hw]
    have := norm_le_of_re_le hMpos hd hh0 hre_big hr₃pos.le hr₃R hwc
    calc ‖h w‖ ≤ 2 * M * r₃ / (R - r₃) := this
      _ = K * M := by rw [hK]; ring
  have h1R : (1 : ℝ) ≤ R := by linarith
  have hsub : ball c 1 ⊆ ball c R := ball_subset_ball h1R
  have hre_small : ∀ z ∈ ball c 1, (h z).re ≤ Real.log 6 := by
    intro z hz
    have hzR := hsub hz
    rw [hhre z hzR]
    have hz2 : 2 ≤ z.re := by
      rw [mem_ball, dist_eq_norm] at hz
      have h1 := (abs_re_le_norm (z - c)).trans_lt hz
      have e1 : (z - c).re = z.re - 3 := by simp [hc]
      rw [e1] at h1
      linarith [(abs_lt.mp h1).1]
    have h1 : Real.log ‖riemannZeta z‖ ≤ Real.log 2 :=
      Real.log_le_log (norm_pos_iff.mpr (hne z hzR)) (norm_riemannZeta_le_two hz2)
    have h3 : Real.log 6 = Real.log 2 + Real.log 3 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    have h4 := neg_le_abs (Real.log ‖riemannZeta c‖)
    linarith
  have hlog6 : 0 < Real.log 6 := Real.log_pos (by norm_num)
  have hsmall : ∀ w, ‖w - c‖ = 1 / 2 → ‖h w‖ ≤ 2 * Real.log 6 := by
    intro w hw
    have hwc : w ∈ closedBall c (1 / 2) := by rw [mem_closedBall, dist_eq_norm, hw]
    have := norm_le_of_re_le hlog6 (hd.mono hsub) hh0 hre_small (by norm_num) (by norm_num) hwc
    calc ‖h w‖ ≤ 2 * Real.log 6 * (1 / 2) / (1 - 1 / 2) := this
      _ = 2 * Real.log 6 := by ring
  have hsc : ‖s - c‖ = 3 - s.re := by
    have e : s - c = ((s.re - 3 : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [hc, ht]
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    ring
  have hann := norm_le_annulus p hd (by norm_num : (0 : ℝ) < 1 / 2) hr₃R hsmall hbig
    (by positivity) (by positivity) (z := s) (by rw [hsc]; linarith) (by rw [hsc]; linarith)
  have hq1 : (‖s - c‖ / (1 / 2)) ^ p ≤ (5 : ℝ) ^ p := by
    apply pow_le_pow_left₀ (by positivity)
    rw [hsc]; linarith
  have hq3 : (‖s - c‖ / r₃) ^ p ≤ ρ ^ p := by
    apply pow_le_pow_left₀ (by positivity)
    rw [hsc, hρ]
    exact div_le_div_of_nonneg_right (by linarith) hr₃pos.le
  have hhs : ‖h s‖ ≤ 2 * Real.log 6 * 5 ^ p + ε * M := by
    calc ‖h s‖ ≤ 2 * Real.log 6 * (‖s - c‖ / (1 / 2)) ^ p + K * M * (‖s - c‖ / r₃) ^ p := hann
      _ ≤ 2 * Real.log 6 * 5 ^ p + K * M * ρ ^ p := by gcongr
      _ = 2 * Real.log 6 * 5 ^ p + (K * ρ ^ p) * M := by ring
      _ ≤ 2 * Real.log 6 * 5 ^ p + ε * M := by gcongr
  have hsR : s ∈ ball c R := by
    rw [mem_ball, dist_eq_norm, hsc]; linarith
  have hlogs : Real.log ‖riemannZeta s‖ = (h s).re + Real.log ‖riemannZeta c‖ := by
    rw [hhre s hsR]; ring
  rw [hlogs]
  calc |(h s).re + Real.log ‖riemannZeta c‖| ≤ |(h s).re| + |Real.log ‖riemannZeta c‖| :=
        abs_add_le _ _
    _ ≤ ‖h s‖ + Real.log 3 := add_le_add (abs_re_le_norm _) hlogc
    _ ≤ 2 * Real.log 6 * 5 ^ p + ε * M + Real.log 3 := by linarith
    _ = 2 * Real.log 6 * 5 ^ p + ε * Real.log 15 + Real.log 3 + ε * Real.log |s.im| := by
        rw [hM, ht]; ring

end Selberg.RadialEuler.ZetaLindelof
