module

public import PrimeNumberTheoremAnd.StrongPNT
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp
public import SelbergOrthogonality.ZeroCount.RvMLocal
public import SelbergOrthogonality.RadialEuler.ZetaLindelof.LogBound

@[expose] public section

noncomputable section
open Complex Set Metric Filter Topology MeromorphicOn
open scoped Classical

namespace Selberg.ShortPrimes

private theorem zeta_one_eq_mul {s : ℂ} (hs : s ≠ 1) :
    riemannZeta₁ s = (s - 1) * riemannZeta s := by
  rw [riemannZeta_eq_inv_sub_mul hs, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hs), one_mul]

private theorem zeta_one_order {s : ℂ} (hs : s ≠ 1) :
    analyticOrderAt riemannZeta₁ s = analyticOrderAt riemannZeta s := by
  have h : riemannZeta₁ =ᶠ[𝓝 s] fun z => (z - 1) * riemannZeta z :=
    Filter.eventually_of_mem (isOpen_compl_singleton.mem_nhds
      (show s ∈ ({1} : Set ℂ)ᶜ from hs)) fun z hz => zeta_one_eq_mul hz
  have ha : AnalyticAt ℂ (fun z : ℂ => z - 1) s := analyticAt_id.sub analyticAt_const
  rw [analyticOrderAt_congr h]
  change analyticOrderAt ((fun z : ℂ => z - 1) * riemannZeta) s = _
  rw [analyticOrderAt_mul ha (analyticOn_riemannZeta s hs),
    ha.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hs), zero_add]

private theorem zeta_one_growth {T : ℝ} (hT : 0 ≤ T) {z : ℂ}
    (hzre : 1 / 4 ≤ z.re) (hzn : ‖z‖ ≤ T + 5) :
    ‖riemannZeta₁ z‖ ≤ 32 * (T + 4) ^ 2 := by
  by_cases hz : z = 1
  · subst z
    rw [riemannZeta₁_one, norm_one]
    nlinarith
  have hz1 : ‖z - 1‖ ≤ 2 * (T + 4) := by
    have h := norm_sub_le z (1 : ℂ)
    rw [norm_one] at h
    linarith
  have hq : ‖z‖ / z.re ≤ 8 * (T + 4) := by
    apply (div_le_iff₀ (by linarith)).mpr
    nlinarith
  have hb := norm_riemannZeta_le z (mem_zetaAbelContinuationDomain_of_re hz (by
    unfold zetaAbelContinuationReLower
    linarith))
  have hinv : ‖z - 1‖ * ‖1 / (z - 1)‖ = 1 := by
    rw [← norm_mul, show (z - 1) * (1 / (z - 1)) = 1 by
      field_simp [sub_ne_zero.mpr hz], norm_one]
  have hm := mul_le_mul_of_nonneg_left hb (norm_nonneg (z - 1))
  rw [← norm_mul, ← zeta_one_eq_mul hz, mul_add, mul_add, mul_one, hinv] at hm
  calc
    ‖riemannZeta₁ z‖ ≤ ‖z - 1‖ + 1 + ‖z - 1‖ * (‖z‖ / z.re) := hm
    _ ≤ 2 * (T + 4) + 1 + 2 * (T + 4) * (8 * (T + 4)) := by gcongr
    _ ≤ 32 * (T + 4) ^ 2 := by nlinarith

theorem exists_window_card_le :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ T : ℝ, 0 ≤ T → ∀ W : Multiset ℂ,
      (∀ ρ ∈ W, ρ.re = 1 / 2 ∧ |ρ.im| ≤ T) →
      (∀ ρ, (W.count ρ : ℕ∞) ≤ analyticOrderAt riemannZeta ρ) →
      ∀ τ : ℝ, ((W.filter fun ρ => |ρ.im - τ| ≤ 1 / 2).card : ℝ) ≤ A * Real.log (T + 4) := by
  let A := (Real.log 96 + 2) / Real.log ((7 / 4) / (5 / 3) : ℝ)
  have hl : 0 < Real.log ((7 / 4) / (5 / 3) : ℝ) := Real.log_pos (by norm_num)
  have h96 : 0 ≤ Real.log 96 := Real.log_nonneg (by norm_num)
  have hA : 0 ≤ A := div_nonneg (by linarith) hl.le
  refine ⟨A, hA, fun T hT W hW hcount τ => ?_⟩
  have hTlog : 1 ≤ Real.log (T + 4) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    linarith [Real.exp_one_lt_d9]
  let V := W.filter fun ρ => |ρ.im - τ| ≤ 1 / 2
  change (V.card : ℝ) ≤ A * Real.log (T + 4)
  by_cases hV : V = 0
  · rw [hV, Multiset.card_zero, Nat.cast_zero]
    positivity
  obtain ⟨ρ₀, hρ₀⟩ := Multiset.exists_mem_of_ne_zero hV
  have hτ : |τ| ≤ T + 1 / 2 := by
    have h₀ := Multiset.mem_filter.mp hρ₀
    have h := abs_sub_abs_le_abs_sub τ ρ₀.im
    rw [abs_sub_comm τ] at h
    linarith [(hW ρ₀ h₀.1).2, h₀.2]
  let c : ℂ := 2 + (τ : ℂ) * I
  have hc_re : c.re = 2 := by simp [c]
  have hc_im : c.im = τ := by simp [c]
  have hc_ne : c ≠ 1 := by
    intro h
    rw [h, one_re] at hc_re
    norm_num at hc_re
  have hc_norm : ‖c‖ ≤ 2 + |τ| := by
    calc
      ‖c‖ ≤ ‖(2 : ℂ)‖ + ‖(τ : ℂ) * I‖ := norm_add_le _ _
      _ = 2 + |τ| := by simp [Real.norm_eq_abs]
  have hc_low : 1 / 3 ≤ ‖riemannZeta₁ c‖ := by
    have h1 : 1 ≤ ‖c - 1‖ := by
      have h := Complex.re_le_norm (c - 1)
      rw [Complex.sub_re, hc_re, one_re] at h
      linarith
    have h2 := RadialEuler.ZetaLindelof.one_third_le_norm_riemannZeta (s := c) hc_re.ge
    rw [zeta_one_eq_mul hc_ne, norm_mul]
    nlinarith [norm_nonneg (riemannZeta c)]
  have hc0 : riemannZeta₁ c ≠ 0 := norm_pos_iff.mp (by linarith)
  have hmem (ρ : ℂ) (hρ : ρ ∈ V) : ρ ∈ closedBall c |(5 / 3 : ℝ)| := by
    have hρ' := Multiset.mem_filter.mp hρ
    have hre := (hW ρ hρ'.1).1
    rw [mem_closedBall, dist_eq_norm, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 3)]
    have hsq : ‖ρ - c‖ ^ 2 ≤ (5 / 3 : ℝ) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, hc_re, hc_im, hre]
      have hsq' : (ρ.im - τ) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
        sq_le_sq.mpr (by simpa using hρ'.2)
      nlinarith [hsq']
    nlinarith [norm_nonneg (ρ - c)]
  let M : ℝ := 32 * (T + 4) ^ 2
  have hM : 1 ≤ M := by dsimp [M]; nlinarith
  have hsphere (z : ℂ) (hz : z ∈ sphere c |(7 / 4 : ℝ)|) : ‖riemannZeta₁ z‖ ≤ M := by
    rw [mem_sphere, dist_eq_norm, abs_of_pos (by norm_num : (0 : ℝ) < 7 / 4)] at hz
    have hre := Complex.abs_re_le_norm (z - c)
    rw [Complex.sub_re, hc_re, hz] at hre
    have hzn : ‖z‖ ≤ T + 5 := calc
      ‖z‖ = ‖z - c + c‖ := by rw [sub_add_cancel]
      _ ≤ ‖z - c‖ + ‖c‖ := norm_add_le _ _
      _ ≤ T + 5 := by linarith
    exact zeta_one_growth hT (by linarith [(abs_le.mp hre).1]) hzn
  have han : AnalyticOnNhd ℂ riemannZeta₁ (closedBall c |(7 / 4 : ℝ)|) :=
    fun z _ => differentiable_riemannZeta₁.analyticAt z
  have hJ := han.sum_divisor_le (r := 5 / 3) (R := 7 / 4) (by norm_num) (by norm_num)
    hM hc0 hsphere
  have han' : AnalyticOnNhd ℂ riemannZeta₁ (closedBall c |(5 / 3 : ℝ)|) :=
    fun z _ => differentiable_riemannZeta₁.analyticAt z
  let D := MeromorphicOn.divisor riemannZeta₁ (closedBall c |(5 / 3 : ℝ)|)
  have hD : 0 ≤ D := han'.divisor_nonneg
  have hord (ρ : ℂ) : analyticOrderAt riemannZeta₁ ρ ≠ ⊤ := by
    apply AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected
      (U := (Set.univ : Set ℂ)) (x := c) (fun z _ => differentiable_riemannZeta₁.analyticAt z)
      isPreconnected_univ (mem_univ c) (mem_univ ρ)
    rw [(differentiable_riemannZeta₁.analyticAt c).analyticOrderAt_eq_zero.mpr hc0]
    exact ENat.zero_ne_top
  have hcountD (ρ : ℂ) (hρ : ρ ∈ V) : (V.count ρ : ℤ) ≤ D ρ := by
    have hρ' := Multiset.mem_filter.mp hρ
    have hρne : ρ ≠ 1 := by
      intro h
      have he := (hW ρ hρ'.1).1
      rw [h, one_re] at he
      norm_num at he
    have hm := hcount ρ
    rw [← zeta_one_order hρne] at hm
    have ho := ENat.toNat_le_toNat hm (hord ρ)
    rw [show V.count ρ = W.count ρ from Multiset.count_filter_of_pos hρ'.2]
    change (W.count ρ : ℤ) ≤ MeromorphicOn.divisor riemannZeta₁ (closedBall c |(5 / 3 : ℝ)|) ρ
    rw [Selberg.divisor_eq_orderNat han' (hmem ρ hρ)]
    exact_mod_cast ho
  have hf := D.finiteSupport (isCompact_closedBall c _)
  let U := V.toFinset ∪ hf.toFinset
  have hcard : (V.card : ℤ) ≤ ∑ᶠ ρ, D ρ := by
    rw [finsum_eq_finsetSum_of_support_subset _ (s := U) (by
      intro ρ hρ
      exact Finset.mem_union_right _ (hf.mem_toFinset.mpr hρ))]
    rw [← Multiset.toFinset_sum_count_eq V, Nat.cast_sum]
    calc
      ∑ ρ ∈ V.toFinset, (V.count ρ : ℤ) ≤ ∑ ρ ∈ V.toFinset, D ρ :=
        Finset.sum_le_sum fun ρ hρ => hcountD ρ (Multiset.mem_toFinset.mp hρ)
      _ ≤ ∑ ρ ∈ U, D ρ :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun ρ _ _ => hD ρ
  have hcard' : (V.card : ℝ) ≤ (∑ᶠ ρ, D ρ : ℤ) := by exact_mod_cast hcard
  have hlog : Real.log (M / ‖riemannZeta₁ c‖) ≤ (Real.log 96 + 2) * Real.log (T + 4) := by
    have hpos := norm_pos_iff.mpr hc0
    have hm : M / ‖riemannZeta₁ c‖ ≤ 3 * M := by
      apply (div_le_iff₀ hpos).mpr
      nlinarith
    calc
      Real.log (M / ‖riemannZeta₁ c‖) ≤ Real.log (3 * M) := Real.log_le_log (by positivity) hm
      _ = Real.log 96 + 2 * Real.log (T + 4) := by
        rw [show 3 * M = 96 * (T + 4) ^ 2 by simp [M]; ring,
          Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        norm_num
      _ ≤ (Real.log 96 + 2) * Real.log (T + 4) := by nlinarith
  calc
    (V.card : ℝ) ≤ (∑ᶠ ρ, D ρ : ℤ) := hcard'
    _ ≤ Real.log (M / ‖riemannZeta₁ c‖) / Real.log ((7 / 4) / (5 / 3)) := hJ
    _ ≤ A * Real.log (T + 4) := by
      dsimp [A]
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hlog hl.le

end Selberg.ShortPrimes
