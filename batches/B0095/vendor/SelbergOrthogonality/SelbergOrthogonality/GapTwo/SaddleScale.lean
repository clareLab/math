module

public import SelbergOrthogonality.GapTwo.Legendre
public import SelbergOrthogonality.GapTwo.SaddleAngle

@[expose] public section

noncomputable section
open Real Filter Asymptotics
open scoped Topology

namespace Selberg.GapTwo

variable {d q : ℝ} {f : Phase}

def epsX (d : ℝ) (f : Phase) (ξ : ℝ) : ℝ := ξ ^ (-(1 / (d * f.lexp - 1)))

def ycr (d q : ℝ) (f : Phase) (ξ : ℝ) : ℝ := critPt d q f ξ * epsX d f ξ ^ (d * f.lexp)

def bc (d q : ℝ) (f : Phase) (ξ e : ℝ) : ℝ :=
  2 * π * f e * q ^ e * epsX d f ξ ^ (f.lexp - e) * ycr d q f ξ ^ (e - 1 / d)

theorem epsX_pos {ξ : ℝ} (hξ : 0 < ξ) : 0 < epsX d f ξ := rpow_pos_of_pos hξ _

theorem crit_sum (hq : 0 < q) (hd : 1 < d) (hf : f.Good d) :
    ∀ᶠ ξ in atTop, ∑ e ∈ f.support, e * bc d q f ξ e = 1 / d ∧
      C₀ d q f / 2 < ycr d q f ξ ∧ ycr d q f ξ < 2 * C₀ d q f ∧ 1 ≤ critPt d q f ξ := by
  obtain ⟨δ, -, M, hev⟩ := critPt_props hq hd hf
  filter_upwards [hev, eventually_gt_atTop 0] with ξ h hξ
  obtain ⟨h1, -, -, hlo, hhi, hR, -, -⟩ := h
  refine ⟨?_, hlo, hhi, h1⟩
  have hR' := hR
  unfold scR at hR'
  unfold Phase.lead at hR'
  rw [sub_eq_zero] at hR'
  refine Eq.trans ?_ hR'.symm
  rw [Phase.sum_split hf.lexp_mem, mul_add, Finset.mul_sum]
  unfold bc ycr epsX
  rw [sub_self, rpow_zero, mul_one]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun e _ => ?_
    ring

theorem bc_low_tendsto (hq : 0 < q) (hd : 1 < d) (hf : f.Good d) {e : ℝ} (he : e ∈ f.low) :
    ∀ τ > 0, ∀ᶠ ξ in atTop, |bc d q f ξ e| ≤ τ := by
  intro τ hτ
  have hdk : 1 < d * f.lexp := hf.2.1
  have hC := C₀_pos hq (by linarith) hf
  obtain ⟨he0, heκ⟩ := hf.mem_low he
  set K := 2 * π * |f e| * q ^ e * max ((C₀ d q f / 2) ^ (e - 1 / d)) ((2 * C₀ d q f) ^ (e - 1 / d))
  have hK : 0 ≤ K := by positivity
  have htend : Tendsto (fun ξ : ℝ => epsX d f ξ ^ (f.lexp - e)) atTop (𝓝 0) := by
    have hpos : 0 < 1 / (d * f.lexp - 1) := by
      have : 0 < d * f.lexp - 1 := by linarith
      positivity
    have h1 : Tendsto (fun ξ : ℝ => epsX d f ξ) atTop (𝓝 0) := tendsto_rpow_neg_atTop hpos
    have h2 := (Real.continuousAt_rpow_const 0 (f.lexp - e) (Or.inr (by linarith))).tendsto.comp h1
    have h0 : (0:ℝ) ^ (f.lexp - e) = 0 := Real.zero_rpow (by linarith)
    rw [h0] at h2
    exact h2
  filter_upwards [crit_sum hq hd hf, htend.eventually (gt_mem_nhds
    (show (0:ℝ) < τ / (K + 1) by positivity)), eventually_gt_atTop 0] with ξ hc hε hξ
  obtain ⟨-, hlo, hhi, -⟩ := hc
  have hy0 : 0 < ycr d q f ξ := lt_trans (by positivity) hlo
  have hyb : ycr d q f ξ ^ (e - 1 / d) ≤
      max ((C₀ d q f / 2) ^ (e - 1 / d)) ((2 * C₀ d q f) ^ (e - 1 / d)) := by
    rcases le_total 0 (e - 1 / d) with hs | hs
    · exact (Real.rpow_le_rpow hy0.le hhi.le hs).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos (by positivity) hlo.le hs).trans (le_max_left _ _)
  have hεpos : 0 ≤ epsX d f ξ ^ (f.lexp - e) := Real.rpow_nonneg (epsX_pos hξ).le _
  unfold bc
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos Real.pi_pos,
    abs_of_pos (Real.rpow_pos_of_pos hq _), abs_of_nonneg hεpos,
    abs_of_pos (Real.rpow_pos_of_pos hy0 _), abs_two]
  calc 2 * π * |f e| * q ^ e * epsX d f ξ ^ (f.lexp - e) * ycr d q f ξ ^ (e - 1 / d)
      ≤ 2 * π * |f e| * q ^ e * epsX d f ξ ^ (f.lexp - e) *
          max ((C₀ d q f / 2) ^ (e - 1 / d)) ((2 * C₀ d q f) ^ (e - 1 / d)) := by gcongr
    _ = K * epsX d f ξ ^ (f.lexp - e) := by unfold K; ring
    _ ≤ (K + 1) * (τ / (K + 1)) := by gcongr; linarith
    _ = τ := by field_simp

end Selberg.GapTwo
