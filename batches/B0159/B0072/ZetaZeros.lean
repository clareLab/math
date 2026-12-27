module

public import B0072.Zeta
public import B0072.Orders
public import SelbergOrthogonality.ZeroCount.RvM
public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import Mathlib.NumberTheory.LSeries.ZetaZeros

@[expose] public section

noncomputable section

namespace B0072

open Complex Filter Finset
open scoped Topology

theorem re_pos_of_riemannZeta_eq_zero {ρ : ℂ} (h0 : riemannZeta ρ = 0) (him : ρ.im ≠ 0) :
    0 < ρ.re ∧ ρ.re < 1 := by
  constructor
  · by_contra hle
    push Not at hle
    obtain ⟨n, hn⟩ := (riemannZeta_eq_zero_iff_of_re_nonpos hle).mp h0
    apply him
    rw [hn]
    simp
  · by_contra hle
    push Not at hle
    exact riemannZeta_ne_zero_of_one_le_re hle h0

def zetaZeros (T : ℝ) : Set ℂ :=
  {ρ | riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T}

theorem zetaZeros_finite (T : ℝ) : (zetaZeros T).Finite := by
  refine ((isCompact_closedBall (0 : ℂ) (T + 1)).inter_riemannZetaZeros_finite).subset ?_
  rintro ρ ⟨h0, h1, h2⟩
  obtain ⟨h3, h4⟩ := re_pos_of_riemannZeta_eq_zero h0 h1.ne'
  refine ⟨?_, h0⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  calc ‖ρ‖ ≤ |ρ.re| + |ρ.im| := Complex.norm_le_abs_re_add_abs_im ρ
    _ ≤ T + 1 := by rw [abs_of_pos h3, abs_of_pos h1]; linarith

theorem analyticOrderNatAt_zetaMulSubOne {ρ : ℂ} (h : ρ ≠ 1) :
    analyticOrderNatAt zetaMulSubOne ρ = analyticOrderNatAt riemannZeta ρ := by
  have he : zetaMulSubOne =ᶠ[𝓝 ρ] fun s => (s - 1) * riemannZeta s := by
    filter_upwards [eventually_ne_nhds h] with s hs using zetaMulSubOne_eq hs
  have hz : AnalyticAt ℂ riemannZeta ρ :=
    analyticOn_riemannZeta ρ (Set.mem_compl_singleton_iff.mpr h)
  simp only [analyticOrderNatAt]
  rw [analyticOrderAt_congr he, analyticOrderAt_fun_mul (by fun_prop) hz,
    (analyticOrderAt_eq_zero (f := fun s : ℂ => s - 1)).mpr (Or.inr (sub_ne_zero.mpr h)), zero_add]

theorem zetaMulSubOne_eq_zero_iff {ρ : ℂ} (h : ρ ≠ 1) :
    zetaMulSubOne ρ = 0 ↔ riemannZeta ρ = 0 := by
  rw [zetaMulSubOne_eq h, mul_eq_zero, or_iff_right (sub_ne_zero.mpr h)]

theorem one_le_analyticOrderNatAt_riemannZeta {ρ : ℂ} (h : ρ ≠ 1) (h0 : riemannZeta ρ = 0) :
    1 ≤ analyticOrderNatAt riemannZeta ρ := by
  have hfe := hasFunctionalEquation_of_continuation zeta_continuation
  have ht := analyticOrderAt_ne_top selbergClass_zeta hfe ρ
  have hz : analyticOrderAt zetaMulSubOne ρ ≠ 0 :=
    analyticOrderAt_ne_zero.mpr ⟨differentiable_zetaMulSubOne.analyticAt ρ,
      (zetaMulSubOne_eq_zero_iff h).mpr h0⟩
  rw [← analyticOrderNatAt_zetaMulSubOne h, Nat.one_le_iff_ne_zero]
  intro hn
  rw [analyticOrderNatAt, ENat.toNat_eq_zero] at hn
  exact hn.elim hz ht

theorem zerosIn_le (T : ℝ) (hT : 0 < T) :
    Selberg.zerosIn zetaMulSubOne (T / 2) (T / 2) ≤
      ∑ ρ ∈ (zetaZeros_finite T).toFinset, (analyticOrderNatAt riemannZeta ρ : ℝ) := by
  set A : Set ℂ := {ρ | zetaMulSubOne ρ = 0 ∧ T / 2 ≤ ρ.im ∧ ρ.im ≤ T / 2 + T / 2}
  have hA : A ⊆ zetaZeros T := by
    rintro ρ ⟨h0, h1, h2⟩
    have him : 0 < ρ.im := by linarith
    have hρ : ρ ≠ 1 := ne_one_of_im_ne him.ne'
    exact ⟨(zetaMulSubOne_eq_zero_iff hρ).mp h0, him, by linarith⟩
  have hfin : A.Finite := (zetaZeros_finite T).subset hA
  change ∑ᶠ ρ ∈ A, (analyticOrderNatAt zetaMulSubOne ρ : ℝ) ≤ _
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  calc ∑ ρ ∈ hfin.toFinset, (analyticOrderNatAt zetaMulSubOne ρ : ℝ)
      = ∑ ρ ∈ hfin.toFinset, (analyticOrderNatAt riemannZeta ρ : ℝ) := by
        refine sum_congr rfl fun ρ hρ => ?_
        have h := hA ((Set.Finite.mem_toFinset hfin).mp hρ)
        rw [analyticOrderNatAt_zetaMulSubOne (ne_one_of_im_ne h.2.1.ne')]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (Set.Finite.toFinset_subset_toFinset.mpr hA)
        fun _ _ _ => Nat.cast_nonneg _

theorem eventually_sum_order_ge : ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
    T * Real.log T / (8 * Real.pi) ≤
      ∑ ρ ∈ (zetaZeros_finite T).toFinset, (analyticOrderNatAt riemannZeta ρ : ℝ) := by
  obtain ⟨C, T₁, h⟩ :=
    zeta_continuation.rvm zeta_one ((hasEulerProduct_iff _).mp selbergClass_zeta.2.2.1)
  rw [zetaGammaFactor_degree] at h
  have hπ := Real.pi_pos
  set K := Real.log 2 / (4 * Real.pi) + |C| / 2 + |C|
  refine ⟨max (max (2 * T₁) 2) (Real.exp (8 * Real.pi * K)), by positivity, fun T hT => ?_⟩
  have hT₁ : 2 * T₁ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hT₂ : 2 ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hT₃ : Real.exp (8 * Real.pi * K) ≤ T := le_trans (le_max_right _ _) hT
  have hTpos : 0 < T := by linarith
  have hb := h (T / 2) (T / 2) (by linarith) (by linarith) le_rfl
  have hlow : 1 / (2 * Real.pi) * (T / 2) * Real.log (T / 2) - C * (T / 2 + Real.log (T / 2))
      ≤ Selberg.zerosIn zetaMulSubOne (T / 2) (T / 2) := by
    have := (abs_le.mp hb).1
    linarith
  refine le_trans ?_ (hlow.trans (zerosIn_le T hTpos))
  have hlog2 : Real.log (T / 2) = Real.log T - Real.log 2 :=
    Real.log_div hTpos.ne' two_ne_zero
  have hlogT : 8 * Real.pi * K ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le hTpos]
    exact hT₃
  have hlogle : Real.log (T / 2) ≤ T := by
    have := Real.log_le_sub_one_of_pos (half_pos hTpos)
    linarith
  have hlog0 : 0 ≤ Real.log (T / 2) := Real.log_nonneg (by linarith)
  have hC1 : C * (T / 2) ≤ |C| / 2 * T := by
    have := le_abs_self C
    nlinarith
  have hC2 : C * Real.log (T / 2) ≤ |C| * T := by
    have := le_abs_self C
    have := abs_nonneg C
    nlinarith
  have hK : T * K ≤ T * Real.log T / (8 * Real.pi) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hmain : 1 / (2 * Real.pi) * (T / 2) * Real.log (T / 2) =
      T * Real.log T / (4 * Real.pi) - T * Real.log 2 / (4 * Real.pi) := by
    rw [hlog2]
    field_simp
    ring
  rw [hmain]
  have hsplit : T * Real.log T / (4 * Real.pi) =
      T * Real.log T / (8 * Real.pi) + T * Real.log T / (8 * Real.pi) := by
    field_simp
    ring
  have hK' : T * K = T * Real.log 2 / (4 * Real.pi) + |C| / 2 * T + |C| * T := by
    simp only [K]
    field_simp
  nlinarith

end B0072
