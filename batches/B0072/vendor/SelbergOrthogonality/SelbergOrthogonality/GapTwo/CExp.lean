module

public import SelbergOrthogonality.GapTwo.Asymp
public import Mathlib.Analysis.SpecialFunctions.Exponential

@[expose] public section

noncomputable section
open Real Complex Filter Asymptotics Topology

namespace Selberg.GapTwo

theorem cexp_expand {ℓ : ℝ → ℝ} (hℓ : HasExp ℓ) (h0 : Tendsto ℓ atTop (𝓝 0)) {K : ℝ} (hK : 0 ≤ K) :
    ∃ (N : ℕ) (P : ℕ → Phase), (∀ k, ∀ e ∈ (P k).support, e ≤ 0) ∧ ∀ M : ℝ, 0 ≤ M →
      ∃ C : ℝ, ∀ᶠ x : ℝ in atTop, ∀ v : ℂ, ‖v‖ ≤ M →
        ‖cexp (v * ℓ x) - ∑ k ∈ Finset.range N, v ^ k / k.factorial * ((P k).eval x : ℂ)‖ ≤
          C * x ^ (-K) := by
  obtain ⟨δ, hδ, hO⟩ := hℓ.isBigO_neg_of_tendsto_zero h0
  obtain ⟨c₁, hc₁, hO1⟩ := hO.exists_pos
  set N := ⌈K / δ⌉₊ with hNdef
  choose P hP using fun k : ℕ => (hℓ.pow k) K
  choose c hc hc' using fun k : ℕ => (hP k).exists_pos
  refine ⟨N, P, ?_, fun M hM => ⟨M ^ N * c₁ ^ N * Real.exp M +
    ∑ k ∈ Finset.range N, M ^ k / k.factorial * c k, ?_⟩⟩
  · intro k e he
    have hb1 : (fun x => ℓ x ^ k) =O[atTop] fun x : ℝ => x ^ (0 : ℝ) :=
      ((h0.pow k).isBigO_one ℝ).congr_right fun x => by rw [Real.rpow_zero]
    have hb2 : (fun x => ℓ x ^ k - (P k).eval x) =O[atTop] fun x : ℝ => x ^ (0 : ℝ) :=
      (hP k).trans (rpow_isBigO_rpow (by linarith))
    have hb : (fun x => (P k).eval x) =O[atTop] fun x : ℝ => x ^ (0 : ℝ) :=
      (hb1.sub hb2).congr_left fun x => by ring
    by_contra hcon
    exact (Finsupp.mem_support_iff.1 he) ((P k).coeff_eq_zero_of_isBigO hb e (not_le.1 hcon))
  have hall : ∀ᶠ x : ℝ in atTop, ∀ k ∈ Finset.range N,
      ‖ℓ x ^ k - (P k).eval x‖ ≤ c k * ‖x ^ (-K)‖ :=
    (Filter.eventually_all_finset _).mpr fun k _ => (hc' k).bound
  filter_upwards [hall, hO1.bound, Metric.tendsto_nhds.mp h0 1 one_pos, eventually_ge_atTop 1]
    with x hx h1 h2 hx1 v hv
  have hx0 : 0 < x := by linarith
  have hxK : ‖x ^ (-K)‖ = x ^ (-K) := by rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hxδ : ‖x ^ (-δ)‖ = x ^ (-δ) := by rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [hxδ, Real.norm_eq_abs] at h1
  rw [Real.dist_eq, sub_zero] at h2
  set y : ℂ := v * (ℓ x : ℂ) with hydef
  have hy : ‖y‖ = ‖v‖ * |ℓ x| := by rw [hydef, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hyM : ‖y‖ ≤ M := by
    rw [hy]; calc ‖v‖ * |ℓ x| ≤ M * 1 := mul_le_mul hv h2.le (abs_nonneg _) hM
      _ = M := mul_one M
  have hy2 : ‖y‖ ≤ M * (c₁ * x ^ (-δ)) := by
    rw [hy]; exact mul_le_mul hv h1 (abs_nonneg _) hM
  have e1 := Complex.norm_exp_sub_sum_le_norm_mul_exp y N
  have hsplit : cexp y - ∑ k ∈ Finset.range N, v ^ k / k.factorial * ((P k).eval x : ℂ) =
      (cexp y - ∑ k ∈ Finset.range N, y ^ k / k.factorial) +
        ∑ k ∈ Finset.range N, v ^ k / k.factorial * (((ℓ x) : ℂ) ^ k - ((P k).eval x : ℂ)) := by
    have : ∑ k ∈ Finset.range N, y ^ k / k.factorial -
        ∑ k ∈ Finset.range N, v ^ k / k.factorial * ((P k).eval x : ℂ) =
        ∑ k ∈ Finset.range N, v ^ k / k.factorial * (((ℓ x) : ℂ) ^ k - ((P k).eval x : ℂ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hydef, mul_pow]; ring
    rw [← this]; ring
  rw [hsplit]
  have hpow : (M * (c₁ * x ^ (-δ))) ^ N ≤ M ^ N * c₁ ^ N * x ^ (-K) := by
    rw [mul_pow, mul_pow, mul_assoc]
    gcongr
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    apply Real.rpow_le_rpow_of_exponent_le hx1
    have : K / δ ≤ N := Nat.le_ceil _
    rw [div_le_iff₀ hδ] at this
    linarith
  have b1 : ‖cexp y - ∑ k ∈ Finset.range N, y ^ k / k.factorial‖ ≤
      M ^ N * c₁ ^ N * Real.exp M * x ^ (-K) := by
    refine e1.trans ?_
    calc ‖y‖ ^ N * Real.exp ‖y‖ ≤ (M * (c₁ * x ^ (-δ))) ^ N * Real.exp M := by
          gcongr
      _ ≤ M ^ N * c₁ ^ N * x ^ (-K) * Real.exp M := by gcongr
      _ = _ := by ring
  have b2 : ‖∑ k ∈ Finset.range N, v ^ k / k.factorial * (((ℓ x) : ℂ) ^ k - ((P k).eval x : ℂ))‖ ≤
      (∑ k ∈ Finset.range N, M ^ k / k.factorial * c k) * x ^ (-K) := by
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    have hk' := hx k hk
    rw [hxK] at hk'
    have hcast : ((ℓ x : ℂ) ^ k - ((P k).eval x : ℂ)) = ((ℓ x ^ k - (P k).eval x : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcast, norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_natCast]
    rw [← Real.norm_eq_abs]
    calc ‖v‖ ^ k / (k.factorial : ℝ) * ‖ℓ x ^ k - (P k).eval x‖ ≤
        M ^ k / k.factorial * (c k * x ^ (-K)) := by gcongr
      _ = _ := by ring
  calc _ ≤ ‖cexp y - ∑ k ∈ Finset.range N, y ^ k / k.factorial‖ +
        ‖∑ k ∈ Finset.range N, v ^ k / k.factorial * (((ℓ x) : ℂ) ^ k - ((P k).eval x : ℂ))‖ :=
        norm_add_le _ _
    _ ≤ M ^ N * c₁ ^ N * Real.exp M * x ^ (-K) +
        (∑ k ∈ Finset.range N, M ^ k / k.factorial * c k) * x ^ (-K) := add_le_add b1 b2
    _ = _ := by ring

end Selberg.GapTwo
