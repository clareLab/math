module

public import SelbergOrthogonality.TwistPrimitive.MovingMeasure
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

noncomputable section

open Complex Filter Set Finset MeasureTheory
open scoped Topology ENNReal

namespace Selberg.Explicit

namespace Moving

variable {ι : Type*} (H : Moving ι)

lemma log_ge_of {T : ℕ} (hT : (16 : ℝ) ≤ T) : 1 ≤ Real.log T := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

lemma rp_le {T : ℕ} (hT : (16 : ℝ) ≤ T) {a : ℝ} (ha : a ≤ -(H.ρ / 2)) :
    (T : ℝ) ^ a ≤ (T : ℝ) ^ (-(H.ρ / 2)) :=
  Real.rpow_le_rpow_of_exponent_le (by linarith) ha

lemma inv_le_x {T : ℕ} (hT : (16 : ℝ) ≤ T) : 1 / (T : ℝ) ≤ (T : ℝ) ^ (-(H.ρ / 2)) := by
  rw [one_div, ← Real.rpow_neg_one]
  exact H.rp_le hT (by linarith [H.ρ_le])

lemma RR_ge_one {T : ℕ} (hT : (16 : ℝ) ≤ T) : 1 ≤ H.RR T :=
  Real.one_le_rpow (by linarith) (by linarith [H.ρ_pos])

lemma RR_div_le {T : ℕ} (hT : (16 : ℝ) ≤ T) : H.RR T / T ≤ (T : ℝ) ^ (-(H.ρ / 2)) := by
  have hT0 : (0 : ℝ) < T := by linarith
  unfold RR
  rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hT0]
  exact H.rp_le hT (by linarith [H.ρ_le])

lemma tau_RR {T : ℕ} (hT : (16 : ℝ) ≤ T) :
    (T : ℝ) ^ (-H.ρ) * H.RR T = (T : ℝ) ^ (-(H.ρ / 2)) := by
  have hT0 : (0 : ℝ) < T := by linarith
  unfold RR
  rw [← Real.rpow_add hT0]
  ring_nf

lemma Np_ge : 3 ≤ H.Np := by unfold Np; omega

lemma RR_pow_ge {T : ℕ} (hT : (16 : ℝ) ≤ T) : (T : ℝ) ^ 3 ≤ H.RR T ^ (2 * H.Np) := by
  have hT0 : (0 : ℝ) ≤ T := by linarith
  have hρ := H.ρ_pos
  have h1 : 3 / H.ρ ≤ (⌈3 / H.ρ⌉₊ : ℝ) := Nat.le_ceil _
  have h2 : (⌈3 / H.ρ⌉₊ : ℝ) ≤ H.Np := by
    unfold Np; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈H.K⌉₊]
  have h3 : 3 ≤ H.ρ * H.Np := by
    have := mul_le_mul_of_nonneg_left (h1.trans h2) hρ.le
    rwa [mul_div_cancel₀ _ hρ.ne'] at this
  unfold RR
  rw [← Real.rpow_natCast ((T : ℝ) ^ (H.ρ / 2)) (2 * H.Np), ← Real.rpow_mul hT0,
    ← Real.rpow_natCast (T : ℝ) 3]
  apply Real.rpow_le_rpow_of_exponent_le (by linarith)
  push_cast
  linarith

lemma T2Np_ge {T : ℕ} (hT : (16 : ℝ) ≤ T) :
    (T : ℝ) ^ H.K * (T : ℝ) ^ 2 ≤ (T : ℝ) ^ (2 * H.Np) := by
  have hT0 : (0 : ℝ) < T := by linarith
  rw [← Real.rpow_natCast (T : ℝ) (2 * H.Np), ← Real.rpow_two, ← Real.rpow_add hT0]
  apply Real.rpow_le_rpow_of_exponent_le (by linarith)
  have := Nat.le_ceil H.K
  have := H.K_nonneg
  unfold Np; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈3 / H.ρ⌉₊]

def K₁ : ℝ := (9 * H.C + |H.c₀|) / Real.pi + 1

lemma K₁_ge : 1 ≤ H.K₁ := by
  unfold K₁
  have := H.C_pos
  have : 0 ≤ (9 * H.C + |H.c₀|) / Real.pi := by positivity
  linarith

lemma NT_le {T : ℕ} (hT : (16 : ℝ) ≤ T) : (H.NT T : ℝ) ≤ H.K₁ * T * Real.log T := by
  have hL := log_ge_of hT
  have hC := H.C_pos
  have hpi := Real.pi_pos
  have hTL : 1 ≤ (T : ℝ) * Real.log T := by nlinarith
  have hlog : Real.log (2 + 4 * T) ≤ 2 * Real.log T := by
    have h1 : (2 + 4 * T : ℝ) ≤ (T : ℝ) ^ 2 := by nlinarith
    calc Real.log (2 + 4 * T) ≤ Real.log ((T : ℝ) ^ 2) := Real.log_le_log (by positivity) h1
      _ = 2 * Real.log T := by rw [Real.log_pow]; norm_num
  have hl0 : 0 ≤ Real.log (2 + 4 * T) := Real.log_nonneg (by linarith)
  have hX : H.C * Real.log (2 + 4 * T) * (4 * T) + H.C + |H.c₀| ≤
      (9 * H.C + |H.c₀|) * (T * Real.log T) := by
    have h1 : H.C * Real.log (2 + 4 * T) * (4 * T) ≤ H.C * (2 * Real.log T) * (4 * T) := by
      gcongr
    have h2 := mul_le_mul_of_nonneg_left hTL hC.le
    have h3 := mul_le_mul_of_nonneg_left hTL (abs_nonneg H.c₀)
    linarith
  unfold NT
  have h0 : 0 ≤ (H.C * Real.log (2 + 4 * T) * (4 * T) + H.C + |H.c₀|) / Real.pi := by
    positivity
  calc (⌈(H.C * Real.log (2 + 4 * T) * (4 * T) + H.C + |H.c₀|) / Real.pi⌉₊ : ℝ)
      ≤ (H.C * Real.log (2 + 4 * T) * (4 * T) + H.C + |H.c₀|) / Real.pi + 1 :=
        (Nat.ceil_lt_add_one h0).le
    _ ≤ (9 * H.C + |H.c₀|) * (T * Real.log T) / Real.pi + T * Real.log T := by
        gcongr
    _ = H.K₁ * T * Real.log T := by unfold K₁; ring

lemma cI_le {T : ℕ} (hT : (16 : ℝ) ≤ T) : H.cI T ≤ 3 * H.K₁ * T * Real.log T := by
  have h := H.NT_le hT
  have hL := log_ge_of hT
  have hK := H.K₁_ge
  have hTL : 1 ≤ H.K₁ * T * Real.log T := by
    have : 1 ≤ (T : ℝ) * Real.log T := by nlinarith
    nlinarith
  unfold cI IT
  rw [Int.card_Icc]
  have e : ((H.NT T : ℤ) + 1 - -(H.NT T : ℤ)).toNat = 2 * H.NT T + 1 := by omega
  rw [e]
  push_cast
  linarith

lemma MT_le {T : ℕ} (hT : (16 : ℝ) ≤ T) : (MT T : ℝ) ≤ 2 * Real.log T ^ 2 := by
  have hL := log_ge_of hT
  unfold MT
  have := Nat.ceil_lt_add_one (sq_nonneg (Real.log T))
  nlinarith

lemma MT_ge (T : ℕ) : Real.log T ^ 2 ≤ MT T := Nat.le_ceil _

lemma Pp_le' {T : ℕ} (hT : (16 : ℝ) ≤ T) : H.Pp T ≤ 3 * H.m / 4 * Real.log T := by
  unfold Pp; have := H.κ_le; have := log_ge_of hT; nlinarith

lemma Pm_ge' {T : ℕ} (hT : (16 : ℝ) ≤ T) : H.m / 4 * Real.log T ≤ H.Pm T := by
  unfold Pm; have := H.κ_le; have := log_ge_of hT; nlinarith

lemma Sg_le : ∃ K₂ : ℝ, 0 ≤ K₂ ∧ ∀ T : ℕ, (16 : ℝ) ≤ T →
    H.Sg T ≤ K₂ * H.RR T * Real.log T := by
  have hLam := Lam_nonneg 0
  have hD := H.Dd_nonneg
  have hm := H.m_pos
  have hpi := Real.pi_pos
  have hK := H.K₁_ge
  refine ⟨Lam 0 * (3 * H.m / (2 * Real.pi) + 1) + 3 * H.K₁ * H.Dd, by positivity,
    fun T hT => ?_⟩
  have hL := log_ge_of hT
  have hR := H.RR_ge_one hT
  have hT0 : (0 : ℝ) < T := by linarith
  have hRL : 1 ≤ H.RR T * Real.log T := by nlinarith
  have h1 : 2 * H.RR T * H.Pp T / Real.pi ≤
      3 * H.m / (2 * Real.pi) * (H.RR T * Real.log T) := by
    rw [div_le_iff₀ hpi]
    have := H.Pp_le' hT
    have hR0 : 0 ≤ H.RR T := by linarith
    calc 2 * H.RR T * H.Pp T ≤ 2 * H.RR T * (3 * H.m / 4 * Real.log T) := by gcongr
      _ = _ := by field_simp; ring
  have h2 : H.cI T * H.Dd / H.RR T ^ (2 * H.Np) ≤ 3 * H.K₁ * H.Dd * (H.RR T * Real.log T) := by
    have hc := H.cI_le hT
    have hp := H.RR_pow_ge hT
    calc H.cI T * H.Dd / H.RR T ^ (2 * H.Np) ≤
        (3 * H.K₁ * T * Real.log T) * H.Dd / (T : ℝ) ^ 3 :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hc hD) (by positivity) hp
      _ = 3 * H.K₁ * H.Dd * Real.log T / (T : ℝ) ^ 2 := by field_simp
      _ ≤ 3 * H.K₁ * H.Dd * Real.log T := div_le_self (by positivity) (by nlinarith)
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          nlinarith
  unfold Sg
  have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 hRL) hLam
  linarith

lemma Xc_le : ∃ K₈ : ℝ, 0 ≤ K₈ ∧ ∀ T : ℕ, (16 : ℝ) ≤ T →
    H.Xc T ≤ K₈ * Real.log T * (T : ℝ) ^ (-(H.ρ / 2)) := by
  obtain ⟨K₂, hK₂, hS⟩ := H.Sg_le
  have hC := H.C_pos
  have hD := H.Dd_nonneg
  have hK := H.K₁_ge
  refine ⟨3 * H.K₁ * H.C * H.Dd * 4 ^ H.Np + 4 * H.C * K₂, by positivity, fun T hT => ?_⟩
  have hL := log_ge_of hT
  have hT0 : (0 : ℝ) < T := by linarith
  have hx := H.inv_le_x hT
  have hRx := H.RR_div_le hT
  have p1 : H.cI T * H.C * H.Dd * 4 ^ H.Np / (T : ℝ) ^ H.Np ≤
      3 * H.K₁ * H.C * H.Dd * 4 ^ H.Np * Real.log T * (T : ℝ) ^ (-(H.ρ / 2)) := by
    have hp : (T : ℝ) ^ 2 ≤ (T : ℝ) ^ H.Np :=
      pow_le_pow_right₀ (by linarith) (by have := H.Np_ge; omega)
    calc H.cI T * H.C * H.Dd * 4 ^ H.Np / (T : ℝ) ^ H.Np ≤
        (3 * H.K₁ * T * Real.log T) * H.C * H.Dd * 4 ^ H.Np / (T : ℝ) ^ 2 := by
          apply div_le_div₀ (by positivity) _ (by positivity) hp
          have := H.cI_le hT
          gcongr
      _ = 3 * H.K₁ * H.C * H.Dd * 4 ^ H.Np * Real.log T * (1 / T) := by field_simp
      _ ≤ _ := by gcongr
  have p2 : 4 * H.C / T * H.Sg T ≤ 4 * H.C * K₂ * Real.log T * (T : ℝ) ^ (-(H.ρ / 2)) := by
    calc 4 * H.C / T * H.Sg T ≤ 4 * H.C / T * (K₂ * H.RR T * Real.log T) := by
          gcongr; exact hS T hT
      _ = 4 * H.C * K₂ * Real.log T * (H.RR T / T) := by ring
      _ ≤ _ := by gcongr
  unfold Xc
  linarith

lemma err_bound : ∃ K₇ : ℝ, ∀ T : ℕ, (16 : ℝ) ≤ T →
    H.err T ≤ K₇ * Real.log T ^ 5 * (T : ℝ) ^ (-(H.ρ / 2)) := by
  obtain ⟨K₂, hK₂, hS⟩ := H.Sg_le
  obtain ⟨K₈, hK₈, hX⟩ := H.Xc_le
  have hm := H.m_pos
  have hc := H.c_pos
  have hK := H.K₁_ge
  have hD := H.Dd_nonneg
  have hLam := Lam_nonneg 0
  have hC := H.C_pos
  refine ⟨8 * K₈ / H.m + 8 * K₂ / H.m + 24 * Lam 0 * H.K₁ / H.c ^ 2 +
    6 * H.K₁ * H.Dd * 16 ^ H.Np / H.c, fun T hT => ?_⟩
  have hL := log_ge_of hT
  have hT0 : (0 : ℝ) < T := by linarith
  have hTpos : 0 < T := by exact_mod_cast hT0
  have hMT := MT_le hT
  have hPm := H.Pm_ge' hT
  have hx0 : 0 ≤ (T : ℝ) ^ (-(H.ρ / 2)) := by positivity
  have hPm0 : 0 < H.m / 4 * Real.log T := by positivity
  have hSg0 := H.Sg_nonneg hTpos
  have hcI0 : 0 ≤ H.cI T := by unfold cI; positivity
  have hXc0 : 0 ≤ H.Xc T := by unfold Xc; positivity
  have t1 : (MT T : ℝ) * H.Xc T / H.Pm T ≤
      8 * K₈ / H.m * Real.log T ^ 2 * (T : ℝ) ^ (-(H.ρ / 2)) := by
    calc (MT T : ℝ) * H.Xc T / H.Pm T ≤ (2 * Real.log T ^ 2) *
        (K₈ * Real.log T * (T : ℝ) ^ (-(H.ρ / 2))) / (H.m / 4 * Real.log T) :=
          div_le_div₀ (by positivity) (mul_le_mul hMT (hX T hT) hXc0 (by positivity)) hPm0 hPm
      _ = _ := by field_simp; ring
  have t2 : H.tau T * H.Sg T / H.Pm T ≤
      8 * K₂ / H.m * Real.log T ^ 2 * (T : ℝ) ^ (-(H.ρ / 2)) := by
    calc H.tau T * H.Sg T / H.Pm T ≤ ((T : ℝ) ^ (-H.ρ) * (2 * Real.log T ^ 2)) *
        (K₂ * H.RR T * Real.log T) / (H.m / 4 * Real.log T) := by
          unfold tau
          apply div_le_div₀ (by have := H.RR_pos T hTpos; positivity) _ hPm0 hPm
          exact mul_le_mul (mul_le_mul_of_nonneg_left hMT (by positivity)) (hS T hT) hSg0
            (by positivity)
      _ = 8 * K₂ / H.m * Real.log T ^ 2 * ((T : ℝ) ^ (-H.ρ) * H.RR T) := by field_simp; ring
      _ = _ := by rw [H.tau_RR hT]
  have t3 : Lam 0 * H.cI T * H.lam T ^ 2 * (2 * H.hh T) ≤
      24 * Lam 0 * H.K₁ / H.c ^ 2 * Real.log T ^ 5 * (T : ℝ) ^ (-(H.ρ / 2)) := by
    have e1 : H.hh T = (T : ℝ) ^ (-(2 : ℝ)) / T / (T : ℝ) ^ H.K / (T : ℝ) ^ H.K := by
      unfold hh
      rw [show -(2 * H.K + 3) = -(2 : ℝ) - 1 - H.K - H.K by ring, Real.rpow_sub hT0,
        Real.rpow_sub hT0, Real.rpow_sub hT0, Real.rpow_one]
    have hTK : 0 < (T : ℝ) ^ H.K := by positivity
    have hcI := H.cI_le hT
    have hlam : H.lam T ≤ (T : ℝ) ^ H.K * (2 * Real.log T ^ 2) / H.c := by
      unfold lam; gcongr
    have hlam0 : 0 ≤ H.lam T := by unfold lam; positivity
    have hh0 : 0 ≤ H.hh T := by unfold hh; positivity
    have h2 : (T : ℝ) ^ (-(2 : ℝ)) ≤ (T : ℝ) ^ (-(H.ρ / 2)) := H.rp_le hT (by linarith [H.ρ_le])
    calc Lam 0 * H.cI T * H.lam T ^ 2 * (2 * H.hh T) ≤
        Lam 0 * (3 * H.K₁ * T * Real.log T) * ((T : ℝ) ^ H.K * (2 * Real.log T ^ 2) / H.c) ^ 2 *
          (2 * H.hh T) := by gcongr
      _ = 24 * Lam 0 * H.K₁ / H.c ^ 2 * Real.log T ^ 5 * (T : ℝ) ^ (-(2 : ℝ)) := by
          rw [e1]; field_simp; ring
      _ ≤ _ := by gcongr
  have t4 : H.om T ≤ 6 * H.K₁ * H.Dd * 16 ^ H.Np / H.c * Real.log T ^ 3 *
      (T : ℝ) ^ (-(H.ρ / 2)) := by
    have hp := H.T2Np_ge hT
    have hcI := H.cI_le hT
    have hTK : 0 < (T : ℝ) ^ H.K := by positivity
    have hx := H.inv_le_x hT
    unfold om lam
    calc H.cI T * H.Dd * 16 ^ H.Np / (T : ℝ) ^ (2 * H.Np) * ((T : ℝ) ^ H.K * MT T / H.c) ≤
        (3 * H.K₁ * T * Real.log T) * H.Dd * 16 ^ H.Np / ((T : ℝ) ^ H.K * (T : ℝ) ^ 2) *
          ((T : ℝ) ^ H.K * (2 * Real.log T ^ 2) / H.c) := by
          gcongr
      _ = 6 * H.K₁ * H.Dd * 16 ^ H.Np / H.c * Real.log T ^ 3 * (1 / T) := by
          field_simp; ring
      _ ≤ _ := by gcongr
  have hL2 : Real.log T ^ 2 ≤ Real.log T ^ 5 := pow_le_pow_right₀ hL (by norm_num)
  have hL3 : Real.log T ^ 3 ≤ Real.log T ^ 5 := pow_le_pow_right₀ hL (by norm_num)
  have u1 : 8 * K₈ / H.m * Real.log T ^ 2 * (T : ℝ) ^ (-(H.ρ / 2)) ≤
      8 * K₈ / H.m * Real.log T ^ 5 * (T : ℝ) ^ (-(H.ρ / 2)) := by gcongr
  have u2 : 8 * K₂ / H.m * Real.log T ^ 2 * (T : ℝ) ^ (-(H.ρ / 2)) ≤
      8 * K₂ / H.m * Real.log T ^ 5 * (T : ℝ) ^ (-(H.ρ / 2)) := by gcongr
  have u4 : 6 * H.K₁ * H.Dd * 16 ^ H.Np / H.c * Real.log T ^ 3 * (T : ℝ) ^ (-(H.ρ / 2)) ≤
      6 * H.K₁ * H.Dd * 16 ^ H.Np / H.c * Real.log T ^ 5 * (T : ℝ) ^ (-(H.ρ / 2)) := by gcongr
  unfold err
  linarith

lemma tendsto_logpow (a : ℕ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun T : ℕ => Real.log T ^ a * (T : ℝ) ^ (-b)) atTop (𝓝 0) := by
  have h := ((isLittleO_log_rpow_rpow_atTop (a : ℝ) hb).tendsto_div_nhds_zero).comp
    tendsto_natCast_atTop_atTop
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with T hT
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  simp only [Function.comp, Real.rpow_natCast]
  rw [Real.rpow_neg hT0.le, div_eq_mul_inv]

lemma ev_small (a : ℕ) {b : ℝ} (hb : 0 < b) (K ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, K * Real.log T ^ a * (T : ℝ) ^ (-b) < ε := by
  have h := (tendsto_logpow a hb).const_mul K
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds hε)] with T hT
  rw [mul_assoc]; exact hT

lemma ev_log_ge (A : ℝ) : ∀ᶠ T : ℕ in atTop, A ≤ Real.log T :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop A

lemma ev_T_ge (A : ℝ) : ∀ᶠ T : ℕ in atTop, A ≤ (T : ℝ) :=
  tendsto_natCast_atTop_atTop.eventually_ge_atTop A

theorem eventually_good : ∀ᶠ T : ℕ in atTop, H.Good T := by
  obtain ⟨K₇, hK₇⟩ := H.err_bound
  have hm := H.m_pos
  have hc := H.c_pos
  have hC := H.C_pos
  have hK := H.K₁_ge
  have hρ := H.ρ_pos
  have hLam := Lam_nonneg 0
  have hρ2 : 0 < H.ρ / 2 := by linarith
  filter_upwards [ev_T_ge 16, H.spacing, H.response, H.crude, H.two, H.card_le,
    ev_small 6 hρ2 (4 * H.m * K₇) 1 one_pos, ev_small 6 hρ2 (4 / H.c) 1 one_pos,
    ev_small 6 hρ2 ((H.K₁ * Real.pi + 2 * H.C + |H.c₀|) / H.c) 1 one_pos,
    ev_small 6 hρ2 2 1 one_pos, ev_log_ge (4 * Lam 0 * (4 * Real.pi / H.m + 2)),
    ev_T_ge (4 * Real.pi / H.m + 1)]
    with T hT hsp hrs hcr htw hcard e1 e2 e3 e4 e5 e6
  have hL := log_ge_of hT
  have hT0 : (0 : ℝ) < T := by linarith
  have hx0 : 0 ≤ (T : ℝ) ^ (-(H.ρ / 2)) := by positivity
  have hL6 : 1 ≤ Real.log T ^ 6 := one_le_pow₀ hL
  have hx1 : (T : ℝ) ^ (-(H.ρ / 2)) ≤ Real.log T ^ 6 * (T : ℝ) ^ (-(H.ρ / 2)) :=
    le_mul_of_one_le_left hx0 hL6
  have hix := H.inv_le_x hT
  have hLT : Real.log T ≤ T := (Real.log_le_sub_one_of_pos hT0).trans (by linarith)
  refine ⟨hT, hsp, hrs, hcr, htw, hcard, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := hK₇ T hT
    rw [le_div_iff₀ (by positivity)]
    have h5 : Real.log T ^ 5 * Real.log T = Real.log T ^ 6 := by ring
    calc H.err T * (4 * H.m * Real.log T) ≤
        K₇ * Real.log T ^ 5 * (T : ℝ) ^ (-(H.ρ / 2)) * (4 * H.m * Real.log T) := by
          gcongr
      _ = 4 * H.m * K₇ * Real.log T ^ 6 * (T : ℝ) ^ (-(H.ρ / 2)) := by ring
      _ ≤ 1 := e1.le
  · have h1 : 4 * Real.pi / (H.m * Real.log T) ≤ 4 * Real.pi / H.m / Real.log T := by
      rw [div_div]
    have h2 : 2 / (T : ℝ) ≤ 2 / Real.log T := by
      gcongr
    have h3 : Lam 0 * (4 * Real.pi / H.m / Real.log T + 2 / Real.log T) ≤ 1 / 4 := by
      rw [← add_div, mul_div_assoc', div_le_iff₀ (by linarith)]
      linarith
    calc Lam 0 * (4 * Real.pi / (H.m * Real.log T) + 2 / T) ≤
        Lam 0 * (4 * Real.pi / H.m / Real.log T + 2 / Real.log T) := by gcongr
      _ ≤ 1 / 4 := h3
  · have hMT := MT_le hT
    have hhT : (T : ℝ) ^ H.K * H.hh T ≤ (T : ℝ) ^ (-(H.ρ / 2)) := by
      unfold Moving.hh
      rw [← Real.rpow_add hT0]
      exact H.rp_le hT (by linarith [H.K_nonneg, H.ρ_le])
    have hh0 : 0 ≤ H.hh T := by unfold Moving.hh; positivity
    rw [div_le_one hc]
    have hL26 : Real.log T ^ 2 ≤ Real.log T ^ 6 := pow_le_pow_right₀ hL (by norm_num)
    calc (T : ℝ) ^ H.K * MT T * (2 * H.hh T) = 2 * MT T * ((T : ℝ) ^ H.K * H.hh T) := by ring
      _ ≤ 2 * (2 * Real.log T ^ 6) * (T : ℝ) ^ (-(H.ρ / 2)) := by gcongr; linarith
      _ = H.c * (4 / H.c * Real.log T ^ 6 * (T : ℝ) ^ (-(H.ρ / 2))) := by field_simp; ring
      _ ≤ H.c * 1 := by gcongr
      _ = H.c := mul_one _
  · have hN := H.NT_le hT
    rw [div_le_iff₀ hc]
    have hTL : 1 ≤ (T : ℝ) * Real.log T := by nlinarith
    have hL16 : Real.log T ≤ Real.log T ^ 6 := le_self_pow₀ hL (by norm_num)
    have h1 : H.NT T * Real.pi + 2 * H.C + |H.c₀| ≤
        (H.K₁ * Real.pi + 2 * H.C + |H.c₀|) * (T * Real.log T) := by
      have := mul_le_mul_of_nonneg_right hN Real.pi_pos.le
      have := mul_le_mul_of_nonneg_left hTL (show 0 ≤ 2 * H.C + |H.c₀| by positivity)
      nlinarith
    have h2 : (H.K₁ * Real.pi + 2 * H.C + |H.c₀|) / H.c * Real.log T * (1 / T) ≤ 1 := by
      calc (H.K₁ * Real.pi + 2 * H.C + |H.c₀|) / H.c * Real.log T * (1 / T) ≤
          (H.K₁ * Real.pi + 2 * H.C + |H.c₀|) / H.c * Real.log T ^ 6 *
            (T : ℝ) ^ (-(H.ρ / 2)) := by gcongr
        _ ≤ 1 := e3.le
    have h3 : (H.K₁ * Real.pi + 2 * H.C + |H.c₀|) * (T * Real.log T) ≤ (T : ℝ) ^ 2 * H.c := by
      have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ H.c * (T : ℝ) ^ 2 by positivity)
      have e : H.c * (T : ℝ) ^ 2 * ((H.K₁ * Real.pi + 2 * H.C + |H.c₀|) / H.c * Real.log T *
          (1 / T)) = (H.K₁ * Real.pi + 2 * H.C + |H.c₀|) * (T * Real.log T) := by
        field_simp
      rw [e] at this
      linarith
    linarith
  · have h1 : 4 * Real.pi / (H.m * Real.log T) ≤ 4 * Real.pi / H.m := by
      rw [← div_div]
      exact div_le_self (by positivity) hL
    linarith
  · have h := H.RR_div_le hT
    have h2 : (T : ℝ) ^ (-(H.ρ / 2)) ≤ 1 / 2 := by
      have : 2 * Real.log T ^ 6 * (T : ℝ) ^ (-(H.ρ / 2)) < 1 := e4
      nlinarith
    rw [div_le_iff₀ hT0] at h
    nlinarith
  · have := MT_ge T
    have h1 : (1 : ℝ) ≤ MT T := by nlinarith
    exact_mod_cast h1

def ZT (T : ℕ) : Finset ℂ :=
  (line_zeros_finite H.Mz_diff H.Mz_ne H.Mz_line (-(4 * T)) (2 * (4 * T))).toFinset

def Qset (T : ℕ) : Finset (H.ZT T → ℕ) :=
  Fintype.piFinset fun ρ => Finset.range (analyticOrderNatAt H.Mz ρ.1 + 1)

def Fx (T : ℕ) (q : H.ZT T → ℕ) (x : ℝ) : ℝ := ∑ ρ, (q ρ : ℝ) * famR T (ρ.1.im - x)

def Bq (D : Archimedean × ℕ × ℕ × ℕ) (T : ℕ) (q : H.ZT T → ℕ) (x : ℝ) : ℝ :=
  (momentB D T x).re - H.Fx T q x

def U (D : Archimedean × ℕ × ℕ × ℕ) (T : ℕ) : Set (ι → ℝ) :=
  ⋃ q ∈ H.Qset T, ⋃ P ∈ (H.IT T).powerset, ⋃ nn ∈ Fintype.piFinset (fun _ : Fin (MT T) => H.IT T),
    ⋃ kk ∈ Fintype.piFinset (fun _ : Fin (MT T) => Finset.range (T ^ 2 + 1)),
      H.Ev (H.Bq D T q) T P nn kk

def bnd (T : ℕ) : ℝ :=
  (8 * H.m * Real.log T * τT T / H.hh T) ^ MT T *
    (1 + MT T * H.hh T * (T : ℝ) ^ H.K) ^ (H.S T).card

lemma card_Qset (T : ℕ) : ((H.Qset T).card : ℝ) ≤ 2 ^ zerosIn H.Mz (-(4 * T)) (2 * (4 * T)) := by
  classical
  have hfin := line_zeros_finite H.Mz_diff H.Mz_ne H.Mz_line (-(4 * T)) (2 * (4 * T))
  have hz : zerosIn H.Mz (-(4 * T)) (2 * (4 * T)) = ∑ ρ ∈ H.ZT T, (analyticOrderNatAt H.Mz ρ : ℝ) := by
    rw [zerosIn_eq_sum (F := H.ZT T) fun ρ h1 h2 h3 _ => by
      simp only [ZT, Set.Finite.mem_toFinset, mem_ofPred_eq]; exact ⟨h1, h2, h3⟩]
    refine sum_congr rfl fun ρ hρ => ?_
    simp only [ZT, Set.Finite.mem_toFinset, mem_ofPred_eq] at hρ
    split_ifs with h
    · rfl
    · exact absurd hρ h
  rw [hz, Qset, Fintype.card_piFinset]
  push_cast
  simp only [card_range]
  calc (∏ ρ : H.ZT T, ((analyticOrderNatAt H.Mz ρ.1 + 1 : ℕ) : ℝ)) ≤
      ∏ ρ : H.ZT T, (2 : ℝ) ^ (analyticOrderNatAt H.Mz ρ.1 : ℝ) := by
        refine prod_le_prod₀ (fun _ _ => by positivity) fun ρ _ => ?_
        rw [Real.rpow_natCast]
        have h2 : analyticOrderNatAt H.Mz ρ.1 + 1 ≤ 2 ^ analyticOrderNatAt H.Mz ρ.1 :=
          Nat.lt_two_pow_self
        exact_mod_cast h2
    _ = 2 ^ ∑ ρ ∈ H.ZT T, (analyticOrderNatAt H.Mz ρ : ℝ) := by
        rw [Real.rpow_sum_of_pos (by norm_num)]
        exact Finset.prod_coe_sort (H.ZT T) fun ρ => (2 : ℝ) ^ (analyticOrderNatAt H.Mz ρ : ℝ)

variable {H} in
lemma Good.U_le [Countable ι] [DecidableEq ι] {T : ℕ} (hg : H.Good T)
    (D : Archimedean × ℕ × ℕ × ℕ) :
    Measure.infinitePi (fun _ : ι => unif) (H.U D T) ≤
      ENNReal.ofReal ((H.Qset T).card *
        (((2 ^ (H.IT T).card * (H.IT T).card ^ MT T * (T ^ 2 + 1) ^ MT T : ℕ) : ℝ) * H.bnd T)) := by
  unfold U
  calc _ ≤ ∑ q ∈ H.Qset T, Measure.infinitePi (fun _ : ι => unif)
        (⋃ P ∈ (H.IT T).powerset, ⋃ nn ∈ Fintype.piFinset (fun _ : Fin (MT T) => H.IT T),
          ⋃ kk ∈ Fintype.piFinset (fun _ : Fin (MT T) => Finset.range (T ^ 2 + 1)),
            H.Ev (H.Bq D T q) T P nn kk) := measure_biUnion_finset_le _ _
    _ ≤ ∑ q ∈ H.Qset T, ∑ P ∈ (H.IT T).powerset, Measure.infinitePi (fun _ : ι => unif)
        (⋃ nn ∈ Fintype.piFinset (fun _ : Fin (MT T) => H.IT T),
          ⋃ kk ∈ Fintype.piFinset (fun _ : Fin (MT T) => Finset.range (T ^ 2 + 1)),
            H.Ev (H.Bq D T q) T P nn kk) := sum_le_sum fun q _ => measure_biUnion_finset_le _ _
    _ ≤ ∑ q ∈ H.Qset T, ∑ P ∈ (H.IT T).powerset,
        ∑ nn ∈ Fintype.piFinset (fun _ : Fin (MT T) => H.IT T),
        Measure.infinitePi (fun _ : ι => unif)
          (⋃ kk ∈ Fintype.piFinset (fun _ : Fin (MT T) => Finset.range (T ^ 2 + 1)),
            H.Ev (H.Bq D T q) T P nn kk) :=
        sum_le_sum fun q _ => sum_le_sum fun P _ => measure_biUnion_finset_le _ _
    _ ≤ ∑ q ∈ H.Qset T, ∑ P ∈ (H.IT T).powerset,
        ∑ nn ∈ Fintype.piFinset (fun _ : Fin (MT T) => H.IT T),
        ∑ kk ∈ Fintype.piFinset (fun _ : Fin (MT T) => Finset.range (T ^ 2 + 1)),
          Measure.infinitePi (fun _ : ι => unif) (H.Ev (H.Bq D T q) T P nn kk) :=
        sum_le_sum fun q _ => sum_le_sum fun P _ => sum_le_sum fun nn _ =>
          measure_biUnion_finset_le _ _
    _ ≤ ∑ q ∈ H.Qset T, ∑ P ∈ (H.IT T).powerset,
        ∑ nn ∈ Fintype.piFinset (fun _ : Fin (MT T) => H.IT T),
        ∑ kk ∈ Fintype.piFinset (fun _ : Fin (MT T) => Finset.range (T ^ 2 + 1)),
          ENNReal.ofReal (H.bnd T) :=
        sum_le_sum fun q _ => sum_le_sum fun P _ => sum_le_sum fun nn _ => sum_le_sum fun kk _ =>
          hg.Ev_le _ P nn kk
    _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
        simp only [sum_const, card_powerset, Fintype.card_piFinset, prod_const, card_range,
          card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

def CM : ℝ := max 0 (Classical.choose H.Mz_count)

lemma CM_nonneg : 0 ≤ H.CM := le_max_left _ _

lemma zT_le {T : ℕ} (hT : (16 : ℝ) ≤ T) :
    zerosIn H.Mz (-(4 * T)) (2 * (4 * T)) ≤ 12 * H.CM * T * Real.log T := by
  have h := Classical.choose_spec H.Mz_count (4 * T) (by linarith)
  have hT0 : (0 : ℝ) < T := by linarith
  have hL := log_ge_of hT
  have hlog : Real.log (2 + 4 * T) ≤ 3 * Real.log T := by
    have h1 : Real.log (2 + 4 * T) ≤ Real.log (6 * T) := Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) hT0.ne'] at h1
    have h6 : Real.log 6 < 2 := by
      have := Real.exp_one_gt_d9
      have h62 : (6 : ℝ) < Real.exp 2 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
      exact (Real.log_lt_iff_lt_exp (by norm_num)).2 h62
    linarith
  have hC : Classical.choose H.Mz_count ≤ H.CM := le_max_right _ _
  calc zerosIn H.Mz (-(4 * T)) (2 * (4 * T)) ≤
      Classical.choose H.Mz_count * (4 * T) * Real.log (2 + 4 * T) := h
    _ ≤ H.CM * (4 * T) * Real.log (2 + 4 * T) := by
        gcongr
        exact Real.log_nonneg (by linarith)
    _ ≤ H.CM * (4 * T) * (3 * Real.log T) := by
        have := H.CM_nonneg
        gcongr
    _ = 12 * H.CM * T * Real.log T := by ring

private theorem total_shape_bound (T : ℕ) (hg : H.Good T)
    (hs : 2 * Real.log T ^ 6 * (T : ℝ) ^ (-(H.ρ / 2)) < 1) :
    (1 + MT T * H.hh T * (T : ℝ) ^ H.K) ^ (H.S T).card ≤ 3 := by
  have hT := hg.T_ge
  have hT0 : (0 : ℝ) < T := by linarith
  have hL := log_ge_of hT
  have hMT := MT_le hT
  have hh0 : 0 < H.hh T := by unfold Moving.hh; positivity
  have hδ0 : 0 ≤ (MT T : ℝ) * H.hh T * (T : ℝ) ^ H.K := by positivity
  have h1 : (1 + MT T * H.hh T * (T : ℝ) ^ H.K) ^ (H.S T).card ≤
      Real.exp (MT T * H.hh T * (T : ℝ) ^ H.K) ^ (H.S T).card :=
    pow_le_pow_left₀ (by positivity)
      (by linarith [Real.add_one_le_exp ((MT T : ℝ) * H.hh T * (T : ℝ) ^ H.K)]) _
  rw [← Real.exp_nat_mul] at h1
  have e : (T : ℝ) ^ H.K * ((T : ℝ) ^ H.K * H.hh T) = (T : ℝ) ^ (-(3 : ℝ)) := by
    unfold Moving.hh
    rw [← Real.rpow_add hT0, ← Real.rpow_add hT0]
    ring_nf
  have h3 : (T : ℝ) ^ (-(3 : ℝ)) ≤ (T : ℝ) ^ (-(H.ρ / 2)) := H.rp_le hT (by linarith [H.ρ_le])
  have hL26 : Real.log T ^ 2 ≤ Real.log T ^ 6 := pow_le_pow_right₀ hL (by norm_num)
  have h2 : ((H.S T).card : ℝ) * (MT T * H.hh T * (T : ℝ) ^ H.K) ≤ 1 := by
    calc ((H.S T).card : ℝ) * (MT T * H.hh T * (T : ℝ) ^ H.K) ≤
        (T : ℝ) ^ H.K * (MT T * H.hh T * (T : ℝ) ^ H.K) := by gcongr; exact hg.cardS
      _ = MT T * ((T : ℝ) ^ H.K * ((T : ℝ) ^ H.K * H.hh T)) := by ring
      _ ≤ (2 * Real.log T ^ 6) * (T : ℝ) ^ (-(H.ρ / 2)) := by
          rw [e]; gcongr; linarith
      _ ≤ 1 := hs.le
  calc _ ≤ _ := h1
    _ ≤ Real.exp 1 := Real.exp_le_exp.2 h2
    _ ≤ 3 := by have := Real.exp_one_lt_d9; linarith

private theorem total_base_bound (T : ℕ) (q : ℝ) (hT : (16 : ℝ) ≤ T) (hq0 : 0 < q)
    (hZ : 48 * H.m * H.K₁ * ((T : ℝ) ^ (⌈2 * H.K⌉₊ + 8) * q ^ T) < 1) :
    H.cI T * ((T : ℝ) ^ 2 + 1) * (8 * H.m * Real.log T / H.hh T) * q ^ T ≤ 1 := by
  have hT0 : (0 : ℝ) < T := by linarith
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hLT : Real.log T ≤ T := (Real.log_le_sub_one_of_pos hT0).trans (by linarith)
  have hcI := H.cI_le hT
  have hL := log_ge_of hT
  have hm := H.m_pos
  have hK := H.K₁_ge
  have e1 : 8 * H.m * Real.log T / H.hh T = 8 * H.m * Real.log T * (T : ℝ) ^ (2 * H.K + 3) := by
    unfold Moving.hh
    rw [Real.rpow_neg hT0.le, div_inv_eq_mul]
  have e2 : (T : ℝ) ^ (2 * H.K + 3) ≤ (T : ℝ) ^ (⌈2 * H.K⌉₊ + 3) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hT1
    push_cast
    linarith [Nat.le_ceil (2 * H.K)]
  have hqT : 0 ≤ q ^ T := by positivity
  calc H.cI T * ((T : ℝ) ^ 2 + 1) * (8 * H.m * Real.log T / H.hh T) * q ^ T ≤
      (3 * H.K₁ * T * T) * (2 * (T : ℝ) ^ 2) * (8 * H.m * T * (T : ℝ) ^ (⌈2 * H.K⌉₊ + 3)) *
        q ^ T := by
        rw [e1]
        have hcT : H.cI T ≤ 3 * H.K₁ * T * T :=
          hcI.trans (mul_le_mul_of_nonneg_left hLT (by positivity))
        gcongr
        nlinarith
    _ = 48 * H.m * H.K₁ * ((T : ℝ) ^ (⌈2 * H.K⌉₊ + 8) * q ^ T) := by ring
    _ ≤ 1 := hZ.le

private theorem total_exponential_bound (T : ℕ) (q : ℝ) (hT : (16 : ℝ) ≤ T)
    (hq0 : 0 < q) (hq1 : q < 1)
    (hLℓ : (3 * H.K₁ + 12 * H.CM + 1) / -Real.log q ≤ Real.log T) :
    (2 : ℝ) ^ zerosIn H.Mz (-(4 * T)) (2 * (4 * T)) *
      ((2 : ℝ) ^ (H.IT T).card * (q ^ T) ^ MT T) ≤ Real.exp (-(T : ℝ)) := by
  have hT0 : (0 : ℝ) < T := by linarith
  have hL := log_ge_of hT
  have hℓ : 0 < -Real.log q := by linarith [Real.log_neg hq0 hq1]
  have hcI := H.cI_le hT
  have hMg := MT_ge T
  set Z := zerosIn H.Mz (-(4 * T)) (2 * (4 * T)) with hZdef
  have hZle := H.zT_le hT
  have e1 : (2 : ℝ) ^ Z = Real.exp (Z * Real.log 2) := by
    rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
  have e2 : (2 : ℝ) ^ (H.IT T).card = Real.exp ((H.IT T).card * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have e3 : (q ^ T) ^ MT T = Real.exp (((T * MT T : ℕ) : ℝ) * Real.log q) := by
    rw [Real.exp_nat_mul, Real.exp_log hq0, ← pow_mul]
  rw [e1, e2, e3, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have hl2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hl20 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hZ0 : 0 ≤ Z := by
    rw [hZdef]; unfold zerosIn
    exact finsum_nonneg fun ρ => finsum_nonneg fun _ => Nat.cast_nonneg _
  have h0 : Z * Real.log 2 ≤ 12 * H.CM * T * Real.log T := by
    have : Z * Real.log 2 ≤ Z := mul_le_of_le_one_right hZ0 hl2.le
    linarith
  have h1 : ((H.IT T).card : ℝ) * Real.log 2 ≤ 3 * H.K₁ * T * Real.log T := by
    have : ((H.IT T).card : ℝ) * Real.log 2 ≤ (H.IT T).card :=
      mul_le_of_le_one_right (by positivity) hl2.le
    exact this.trans hcI
  have h2 : ((T * MT T : ℕ) : ℝ) * Real.log q ≤ T * Real.log T ^ 2 * Real.log q := by
    push_cast
    have := mul_le_mul_of_nonneg_left hMg hT0.le
    nlinarith
  have h3 : 3 * H.K₁ + 12 * H.CM + 1 ≤ -Real.log q * Real.log T := by
    rw [div_le_iff₀ hℓ] at hLℓ; linarith
  have h4 : (T : ℝ) * Real.log T * (3 * H.K₁ + 12 * H.CM - -Real.log q * Real.log T) ≤
      (T : ℝ) * Real.log T * (-1) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  nlinarith

lemma total_ev : ∀ᶠ T : ℕ in atTop,
    ((H.Qset T).card : ℝ) *
      (((2 ^ (H.IT T).card * (H.IT T).card ^ MT T * (T ^ 2 + 1) ^ MT T : ℕ) : ℝ) * H.bnd T) ≤
      3 * Real.exp (-(T : ℝ)) := by
  set q : ℝ := 1 - 1 / 1000 with hqdef
  have hq0 : 0 < q := by norm_num [hqdef]
  have hq1 : q < 1 := by norm_num [hqdef]
  have hρ2 : 0 < H.ρ / 2 := by linarith [H.ρ_pos]
  have hlim := (tendsto_pow_const_mul_const_pow_of_abs_lt_one (⌈2 * H.K⌉₊ + 8)
    (show |q| < 1 by rw [abs_of_pos hq0]; exact hq1)).const_mul (48 * H.m * H.K₁)
  rw [mul_zero] at hlim
  filter_upwards [H.eventually_good, hlim.eventually (gt_mem_nhds one_pos),
    ev_log_ge ((3 * H.K₁ + 12 * H.CM + 1) / -Real.log q), ev_small 6 hρ2 2 1 one_pos] with T hg hZ hLℓ hs
  have hT := hg.T_ge
  have hL := log_ge_of hT
  have hm := H.m_pos
  have hcI0 : 0 ≤ H.cI T := by unfold cI; positivity
  have hh0 : 0 < H.hh T := by unfold Moving.hh; positivity
  have hτ : τT T = q ^ T * q ^ T := by
    show (1 - 1 / 1000 : ℝ) ^ (2 * T) = q ^ T * q ^ T
    rw [hqdef]; ring
  have hSb := H.total_shape_bound T hg hs
  have hZ' := H.total_base_bound T q hT hq0 hZ
  have hb : H.cI T * ((T : ℝ) ^ 2 + 1) * (8 * H.m * Real.log T / H.hh T) * τT T ≤ q ^ T := by
    rw [hτ, ← mul_assoc]
    have hqT : 0 ≤ q ^ T := by positivity
    calc _ ≤ 1 * q ^ T := by gcongr
      _ = q ^ T := one_mul _
  have hb0 : 0 ≤ H.cI T * ((T : ℝ) ^ 2 + 1) * (8 * H.m * Real.log T / H.hh T) * τT T := by
    unfold τT; positivity
  set Z := zerosIn H.Mz (-(4 * T)) (2 * (4 * T))
  have hexp := H.total_exponential_bound T q hT hq0 hq1 hLℓ
  have hQ : ((H.Qset T).card : ℝ) ≤ (2 : ℝ) ^ Z := H.card_Qset T
  unfold bnd
  push_cast
  have e : (2 : ℝ) ^ (H.IT T).card * ((H.IT T).card : ℝ) ^ MT T * ((T : ℝ) ^ 2 + 1) ^ MT T *
      ((8 * H.m * Real.log T * τT T / H.hh T) ^ MT T *
        (1 + MT T * H.hh T * (T : ℝ) ^ H.K) ^ (H.S T).card) =
      (2 : ℝ) ^ (H.IT T).card *
        (H.cI T * ((T : ℝ) ^ 2 + 1) * (8 * H.m * Real.log T / H.hh T) * τT T) ^ MT T *
          (1 + MT T * H.hh T * (T : ℝ) ^ H.K) ^ (H.S T).card := by
    unfold cI; simp only [mul_pow, div_pow]; ring
  rw [e]
  have hpow := pow_le_pow_left₀ hb0 hb (MT T)
  have hrest : (2 : ℝ) ^ (H.IT T).card *
      (H.cI T * ((T : ℝ) ^ 2 + 1) * (8 * H.m * Real.log T / H.hh T) * τT T) ^ MT T *
        (1 + MT T * H.hh T * (T : ℝ) ^ H.K) ^ (H.S T).card ≤
      (2 : ℝ) ^ (H.IT T).card * (q ^ T) ^ MT T * 3 := by gcongr
  have hr0 : 0 ≤ (2 : ℝ) ^ (H.IT T).card *
      (H.cI T * ((T : ℝ) ^ 2 + 1) * (8 * H.m * Real.log T / H.hh T) * τT T) ^ MT T *
        (1 + MT T * H.hh T * (T : ℝ) ^ H.K) ^ (H.S T).card := by positivity
  calc _ ≤ (2 : ℝ) ^ Z * ((2 : ℝ) ^ (H.IT T).card * (q ^ T) ^ MT T * 3) :=
        mul_le_mul hQ hrest hr0 (by positivity)
    _ = (2 : ℝ) ^ Z * ((2 : ℝ) ^ (H.IT T).card * (q ^ T) ^ MT T) * 3 := by ring
    _ ≤ Real.exp (-(T : ℝ)) * 3 := mul_le_mul_of_nonneg_right hexp (by norm_num)
    _ = _ := mul_comm _ _

theorem U_tendsto [Countable ι] [DecidableEq ι] (D : Archimedean × ℕ × ℕ × ℕ) :
    Tendsto (fun T => Measure.infinitePi (fun _ : ι => unif) (H.U D T)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun T : ℕ => ENNReal.ofReal (3 * Real.exp (-(T : ℝ)))) atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).const_mul 3
    rw [mul_zero] at h
    have h' := ENNReal.tendsto_ofReal h
    rwa [ENNReal.ofReal_zero] at h'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [H.eventually_good, H.total_ev] with T hg ht
  exact (hg.U_le D).trans (ENNReal.ofReal_le_ofReal ht)

end Moving

end Selberg.Explicit
