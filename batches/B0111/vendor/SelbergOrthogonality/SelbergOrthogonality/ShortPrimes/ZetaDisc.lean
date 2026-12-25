module

public import PrimeNumberTheoremAnd.StrongPNT
public import SelbergOrthogonality.RadialEuler.ZetaLindelof.LogBound

@[expose] public section

noncomputable section
open Complex Set Metric
open scoped Classical

namespace Selberg.ShortPrimes

private theorem finite_disc_zeros {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) (hf0 : f 0 = 1) :
    (SetOfZeros 1 f).Finite := by
  by_contra! hinf
  have hi : (closedBall (0 : ℂ) 1 ∩ {z | f z = 0}).Infinite := by
    convert hinf using 1
    ext z
    simp [SetOfZeros, mem_closedBall, dist_zero_right]
  obtain ⟨x, hx, hacc⟩ := hi.exists_accPt_of_subset_isCompact
    (isCompact_closedBall (0 : ℂ) 1) inter_subset_left
  have hfeq : EqOn f 0 (closedBall 0 1) := by
    refine hf.eqOn_zero_of_preconnected_of_mem_closure isPreconnected_closedBall hx ?_
    simp only [mem_closure_iff_clusterPt, ← accPt_principal_iff_clusterPt]
    exact hacc.mono (Filter.principal_mono.mpr fun _ h => h.2)
  have h := hfeq (mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 1))
  simp [hf0] at h

theorem zeta_disc_bound (hRH : _root_.RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : ℂ) (δ : ℝ), 1 / 4 ≤ s.re → s.re ≤ 2 →
      3 ≤ |s.im| → 0 < δ → δ ≤ 1 →
      (∀ ρ : ℂ, ρ.re = 1 / 2 → riemannZeta ρ = 0 → δ ≤ ‖s - ρ‖) →
      ‖deriv riemannZeta s / riemannZeta s‖ ≤ C * Real.log |s.im| / δ := by
  let r' : ℝ := 7 / 8
  let r : ℝ := 9 / 10
  let R' : ℝ := 23 / 25
  let R : ℝ := 15 / 16
  let M := 16 * r ^ 2 / (r - r') ^ 3 + 1 / ((R ^ 2 / R' - R') * Real.log (R / R'))
  let N := 1 / Real.log (R / r)
  have hM : 0 < M := by
    have h1 : 0 < R ^ 2 / R' - R' := by norm_num [R, R']
    have h2 : 0 < Real.log (R / R') := Real.log_pos (by norm_num [R, R'])
    have h3 : 0 < r - r' := by norm_num [r, r']
    dsimp [M]
    positivity
  have hN : 0 < N := one_div_pos.mpr (Real.log_pos (by norm_num [R, r]))
  let D := Real.log 120 + 1
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨(M + 2 * N) * D, by positivity, ?_⟩
  intro s δ hslo hshi ht hd hd1 hsep
  let t := s.im
  let c : ℂ := 2 + (t : ℂ) * I
  let f : ℂ → ℂ := fun w => riemannZeta (c + 2 * w) / riemannZeta c
  let B : ℝ := 120 * |t|
  have hc : c.re = 2 := by simp [c]
  have hcim : c.im = t := by simp [c]
  have hcn : 1 / 3 ≤ ‖riemannZeta c‖ :=
    Selberg.RadialEuler.ZetaLindelof.one_third_le_norm_riemannZeta (by rw [hc])
  have hcz : riemannZeta c ≠ 0 := norm_pos_iff.mp (by linarith)
  have hgeom (w : ℂ) (hw : ‖w‖ ≤ 1) :
      1 ≤ |(c + 2 * w).im| ∧ |(c + 2 * w).im| ≤ |t| + 2 := by
    have him := (Complex.abs_im_le_norm w).trans hw
    rw [show (c + 2 * w).im = t + 2 * w.im by simp [Complex.mul_im, hcim]]
    have ht' : 3 ≤ |t| := ht
    have hlow := abs_sub_abs_le_abs_sub t (-(2 * w.im))
    rw [abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), sub_neg_eq_add] at hlow
    have hu := abs_add_le t (2 * w.im)
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hu
    exact ⟨by linarith, by linarith⟩
  have hpole (w : ℂ) (hw : ‖w‖ ≤ 1) : c + 2 * w ≠ 1 := by
    intro h
    have h' := (hgeom w hw).1
    rw [h] at h'
    norm_num at h'
  have hf : AnalyticOnNhd ℂ f (closedBall 0 1) := by
    intro w hw
    have hn : ‖w‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hw
    have hA : AnalyticAt ℂ (fun x : ℂ => c + 2 * x) w := by fun_prop
    exact ((analyticAt_riemannZeta (hpole w hn)).comp (f := fun x : ℂ => c + 2 * x) hA).div_const
  have hf0 : f 0 = 1 := by simp [f, hcz]
  have hfin := finite_disc_zeros hf hf0
  have hB : 1 < B := by dsimp [B]; linarith [show 3 ≤ |t| from ht]
  have hblog : Real.log B ≤ D * Real.log |t| := by
    have hlog : 1 ≤ Real.log |t| := (logt_gt_one ht).le
    dsimp [B, D]
    rw [Real.log_mul (by norm_num) (by positivity)]
    nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 120)]
  have hfb (w : ℂ) (hw : ‖w‖ ≤ R) : ‖f w‖ ≤ B := by
    have hw1 : ‖w‖ ≤ 1 := hw.trans (by norm_num [R])
    obtain ⟨htime, htime'⟩ := hgeom w hw1
    let v := c + 2 * w
    have hre := Complex.abs_re_le_norm w
    have hvr : v.re = 2 + 2 * w.re := by simp [v, Complex.mul_re, hc]
    have hvlo : 1 / 8 ≤ v.re := by rw [hvr]; dsimp [R] at hw; linarith [(abs_le.mp hre).1]
    have hvhi : v.re ≤ 4 := by rw [hvr]; linarith [(abs_le.mp hre).2]
    have hvnorm : ‖v‖ ≤ 4 * |t| := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      rw [abs_of_nonneg (by linarith : 0 ≤ v.re)]
      change |v.im| ≤ _ at htime'
      linarith [show 3 ≤ |t| from ht]
    have hdist : 1 ≤ ‖v - 1‖ := by
      refine htime.trans ?_
      simpa [v, Complex.sub_im] using Complex.abs_im_le_norm (v - 1)
    have hσ : zetaAbelContinuationReLower < v.re := by
      unfold zetaAbelContinuationReLower
      linarith
    have hz := norm_riemannZeta_le v (mem_zetaAbelContinuationDomain_of_re (hpole w hw1) hσ)
    have h₁ : ‖1 / (v - 1)‖ ≤ 1 := by
      rw [one_div, norm_inv]
      exact inv_le_one_of_one_le₀ hdist
    have h₂ : ‖v‖ / v.re ≤ 32 * |t| := by
      refine (div_le_iff₀ (by linarith : 0 < v.re)).mpr ?_
      nlinarith [abs_nonneg t]
    have hz' : ‖riemannZeta v‖ ≤ 40 * |t| := by
      linarith [show 3 ≤ |t| from ht]
    change ‖riemannZeta v / riemannZeta c‖ ≤ B
    rw [norm_div, div_le_iff₀ (by linarith : 0 < ‖riemannZeta c‖)]
    dsimp [B]
    nlinarith [abs_nonneg t]
  let z := (s - c) / 2
  have hz : c + 2 * z = s := by dsimp [z]; ring
  have hzn : ‖z‖ ≤ r' := by
    have he : s - c = ((s.re - 2 : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [hc, hcim, t]
    change ‖(s - c) / 2‖ ≤ r'
    rw [norm_div, he, Complex.norm_real, Real.norm_eq_abs]
    norm_num [r']
    rw [abs_of_nonpos (by linarith)]
    linarith
  have hzero (w : ℂ) (hw : ‖w‖ ≤ 1) (hwz : f w = 0) :
      δ ≤ ‖s - (c + 2 * w)‖ := by
    have hζ : riemannZeta (c + 2 * w) = 0 := (div_eq_zero_iff.mp hwz).resolve_right hcz
    have htriv : ¬ ∃ n : ℕ, c + 2 * w = -2 * (n + 1) := by
      rintro ⟨n, he⟩
      have h' := (hgeom w hw).1
      rw [he] at h'
      norm_num at h'
    exact hsep _ (hRH _ hζ htriv (hpole w hw)) hζ
  have hfz : f z ≠ 0 := by
    intro h
    have h' := hzero z (hzn.trans (by norm_num [r'])) h
    rw [hz, sub_self, norm_zero] at h'
    linarith
  have hzmem : z ∈ closedBall 0 r' \ SetOfZeros R' f :=
    ⟨by simpa [mem_closedBall, dist_zero_right] using hzn, fun h => hfz h.2⟩
  have hr1 : r < 1 := by norm_num [r]
  let S := (finiteSetOfZeros_mono hr1 hfin).toFinset
  have hZ := ZerosBound (r := r) (R := R) (B := B)
    (by norm_num [r]) hr1 (by norm_num [r, R]) (by norm_num [R]) hf hf0 hfin hfb
  have hZ' : ∑ w ∈ S, (analyticOrderNatAt f w : ℝ) ≤ N * Real.log B := by
    exact_mod_cast hZ
  have hFB := FinalBound (r' := r') (r := r) (R' := R') (R := R) hB
    (by norm_num [r']) (by norm_num [r', r]) hr1 (by norm_num [r, R'])
    (by norm_num [R', R]) (by norm_num [R]) hf hf0 hfin hfb hzmem
  have hdist (w : ℂ) (hw : w ∈ S) : δ ≤ 2 * ‖z - w‖ := by
    have hw' := (finiteSetOfZeros_mono hr1 hfin).mem_toFinset.mp hw
    have h' := hzero w (hw'.1.trans hr1.le) hw'.2
    have he : s - (c + 2 * w) = 2 * (z - w) := by rw [← hz]; ring
    rw [he, norm_mul] at h'
    simpa using h'
  have hsum : ‖∑ w ∈ S, (analyticOrderNatAt f w : ℂ) / (z - w)‖ ≤
      2 * (N * Real.log B) / δ := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ w ∈ S, (2 * (analyticOrderNatAt f w : ℝ) / δ) := by
        apply Finset.sum_le_sum
        intro w hw
        have hdist' := hdist w hw
        have hn : 0 < ‖z - w‖ := by linarith
        rw [norm_div, Complex.norm_natCast, div_le_div_iff₀ hn hd]
        nlinarith [Nat.cast_nonneg (α := ℝ) (analyticOrderNatAt f w)]
      _ = 2 * (∑ w ∈ S, (analyticOrderNatAt f w : ℝ)) / δ := by
        rw [← Finset.sum_div, ← Finset.mul_sum]
      _ ≤ _ := by gcongr
  have hder : HasDerivAt f (deriv riemannZeta s * 2 / riemannZeta c) z := by
    have hfun : HasDerivAt (fun w : ℂ => c + 2 * w) 2 z := by
      simpa using ((hasDerivAt_id z).const_mul (2 : ℂ)).const_add c
    have hζ : HasDerivAt riemannZeta (deriv riemannZeta s) (c + 2 * z) := by
      have hh := (differentiableAt_riemannZeta (hpole z (hzn.trans (by norm_num [r'])))).hasDerivAt
      simpa only [hz] using hh
    exact ((hζ.comp z hfun).div_const _)
  have hζs : riemannZeta s ≠ 0 := by
    intro h
    apply hfz
    simp [f, hz, h]
  have hquot : deriv f z / f z = 2 * (deriv riemannZeta s / riemannZeta s) := by
    rw [hder.deriv]
    simp only [f, hz]
    field_simp
  have hbound : ‖deriv f z / f z‖ ≤ M * Real.log B + 2 * (N * Real.log B) / δ := by
    calc
      _ = ‖(deriv f z / f z - ∑ w ∈ S, (analyticOrderNatAt f w : ℂ) / (z - w)) +
        ∑ w ∈ S, (analyticOrderNatAt f w : ℂ) / (z - w)‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add hFB hsum)
  rw [hquot, norm_mul, norm_ofNat] at hbound
  have hlB : 0 ≤ Real.log B := Real.log_nonneg hB.le
  have hbound' : ‖deriv riemannZeta s / riemannZeta s‖ ≤
      M * Real.log B + 2 * (N * Real.log B) / δ := by linarith [norm_nonneg (deriv riemannZeta s / riemannZeta s)]
  have hmain : ‖deriv riemannZeta s / riemannZeta s‖ ≤
      (M + 2 * N) * Real.log B / δ := by
    refine hbound'.trans ?_
    have hL : M * Real.log B ≤ (M * Real.log B) / δ :=
      (le_div_iff₀ hd).mpr (mul_le_of_le_one_right (mul_nonneg hM.le hlB) hd1)
    calc
      _ ≤ M * Real.log B / δ + 2 * (N * Real.log B) / δ := by gcongr
      _ = _ := by ring
  refine hmain.trans ?_
  rw [mul_assoc]
  gcongr

end Selberg.ShortPrimes
