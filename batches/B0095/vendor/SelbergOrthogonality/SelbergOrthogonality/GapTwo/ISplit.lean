module

public import SelbergOrthogonality.GapTwo.IParam

@[expose] public section

noncomputable section
open Real Complex MeasureTheory Set Filter Topology

namespace Selberg.GapTwo

def Eterm (d Lr : ℝ) (f : Phase) (X : ℝ) (w : ℂ) (n : ℝ) : ℂ :=
  ∫ t in (-(Lam d Lr f n ^ (-(2 / 5 : ℝ))))..(Lam d Lr f n ^ (-(2 / 5 : ℝ))),
    F1 d f.lexp f.support (fun e => 2 * π * f e * Real.exp (e * Lsd d Lr f n) / Lam d Lr f n)
      (Real.exp (f.lexp * Lsd d Lr f n)) X (Lam d Lr f n) w ((1 - I) * t) * (1 - I)

theorem tendsto_critPt {d q : ℝ} {f : Phase} (hq : 0 < q) (hd : 1 < d) (hf : f.Good d) :
    Tendsto (fun ξ => critPt d q f ξ) atTop atTop := by
  have hC := C₀_pos hq (by linarith) hf
  refine tendsto_atTop_mono' atTop ?_
    (Tendsto.const_mul_atTop (by positivity : 0 < C₀ d q f / 2) tendsto_id)
  filter_upwards [ev_x0 hq hd hf] with ξ h using h.2.1

theorem tendsto_Lam {d Lr : ℝ} {f : Phase} (hd : 1 < d) (hf : f.Good d) :
    Tendsto (fun ξ => Lam d Lr f ξ) atTop atTop := by
  have hx := tendsto_critPt (Real.exp_pos (-Lr)) hd hf
  have hd0 : 0 < d := by linarith
  have h2 := (tendsto_rpow_atTop (show 0 < 1 / d by positivity)).comp hx
  refine h2.congr' ?_
  filter_upwards [ev_x0 (Real.exp_pos (-Lr)) hd hf, eventually_gt_atTop 0] with ξ h hξ
  exact (Lam_eq hξ (by linarith [h.2.2.1])).symm

theorem exp_le_rpow_of {x c s : ℝ} (hx : 0 < x) (h : x ^ s * Real.exp (-c) ≤ 1) :
    Real.exp (-c) ≤ x ^ (-s) := by
  rw [Real.rpow_neg hx.le, le_inv_comm₀ (Real.exp_pos _) (by positivity)]
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)] at h
  rw [Real.exp_neg, inv_inv]
  exact h

theorem pow_exp_le {x c p s : ℝ} (hx : 0 < x) (h : x ^ (p + s) * Real.exp (-c) ≤ 1) :
    x ^ p * Real.exp (-c) ≤ x ^ (-s) := by
  have e1 : x ^ p = x ^ (p + s) * x ^ (-s) := by
    rw [← Real.rpow_add hx]; ring_nf
  rw [e1]
  calc x ^ (p + s) * x ^ (-s) * Real.exp (-c) = (x ^ (p + s) * Real.exp (-c)) * x ^ (-s) := by
        ring
    _ ≤ 1 * x ^ (-s) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = x ^ (-s) := one_mul _

theorem expInt_nonneg (s p a : ℝ) : 0 ≤ expInt s p a :=
  integral_nonneg fun _ => (Real.exp_pos _).le

private theorem diagonal_im_lower {d : ℝ} {S : Finset ℝ} {b : ℝ → ℝ} {B φ a₀ an : ℝ}
    (hφ1 : φ ≤ 1) (han : a₀ ≤ an) (hD1 : Dk d S b 1 = 0) (hD2 : Dk d S b 2 = -an)
    (hbB : ∀ e ∈ S, |b e| ≤ B)
    (h16 : 16 * (|1 / d| ^ 3 * Real.exp (|1 / d| * 2) +
      ∑ e ∈ S, B * (|e| ^ 3 * Real.exp (|e| * 2))) * φ ≤ a₀)
    (t : ℝ) (ht : |t| ≤ φ) : an / 2 * t ^ 2 ≤ (Psi d S b ((1 - I) * t)).im := by
  let Mbd := |1 / d| ^ 3 * Real.exp (|1 / d| * 2) +
    ∑ e ∈ S, B * (|e| ^ 3 * Real.exp (|e| * 2))
  have h := ImD_bound d S b hD1 hD2 ht
  have hM : Mtay d S b (2 * φ) ≤ Mbd := Mtay_le hbB (by linarith)
  have hat := abs_nonneg t
  have hB : 0 ≤ Mbd := (by unfold Mtay; positivity : 0 ≤ Mtay d S b (2 * φ)).trans hM
  have h16' : 16 * Mbd * φ ≤ a₀ := h16
  have ht2 := sq_nonneg t
  have ht3 : |t| ^ 3 = |t| * t ^ 2 := by rw [pow_succ', sq_abs]
  have h8 : 8 * Mtay d S b (2 * φ) * |t| ^ 3 ≤ a₀ / 2 * t ^ 2 := by
    rw [ht3]
    have hM0 : 0 ≤ Mtay d S b (2 * φ) := by unfold Mtay; positivity
    calc 8 * Mtay d S b (2 * φ) * (|t| * t ^ 2) ≤ 8 * Mbd * (φ * t ^ 2) := by gcongr
      _ = 16 * Mbd * φ / 2 * t ^ 2 := by ring
      _ ≤ a₀ / 2 * t ^ 2 := by gcongr
  have hh := mul_nonneg (sub_nonneg.mpr han) ht2
  rw [sub_mul] at hh
  linarith

private def ray_error_constant (d Lr : ℝ) (f : Phase) (w : ℂ) (φ mC mG : ℝ) : ℝ :=
  Real.exp (w.im * (π * d / 2)) *
    (2 * Real.exp (1 + 2 * π * f.mass) * (1 + 2 * π * f.mass) * Real.exp (|w.im| * |φ|) *
        expInt (Real.sin (1 / d * φ)) (1 / d) (w.re + f.lowexp) * Real.exp (-Lr) ^ f.lowexp +
      Real.exp (|w.im| * |φ|) * expInt (mC / 2) (1 / d) w.re +
      Real.exp (|w.im| * |φ|) * expInt (Real.sin (1 / d * φ) / 2) (1 / d) w.re +
      2 * φ * (2 * Real.exp (2 * ‖w‖ * φ)) * (C₀ d (Real.exp (-Lr)) f / 2) ^ (-f.lowexp) +
      Real.exp (|w.im| * |φ|) * expInt (mG / 2) f.lexp w.re *
        (C₀ d (Real.exp (-Lr)) f / 2) ^ (-f.lowexp))

private def ray_error_terms (d Lr : ℝ) (f : Phase) (w : ℂ) (n : ℕ) (φ mC mG an : ℝ) : ℝ :=
  let Λ := Lam d Lr f n
  let L := Lsd d Lr f n
  2 * Real.exp (1 + 2 * π * f.mass) * (1 + 2 * π * f.mass) * Real.exp (f.lowexp * L) *
      Real.exp (|w.im| * |φ|) *
      (Λ ^ (-((w.re + f.lowexp) / (1 / d))) *
        expInt (Real.sin (1 / d * φ)) (1 / d) (w.re + f.lowexp)) +
    Real.exp (|w.im| * |φ|) * (Real.exp (-(Λ * (mC / 2) * Real.exp (1 / d * -L))) *
      (Λ ^ (-(w.re / (1 / d))) * expInt (mC / 2) (1 / d) w.re)) +
    Real.exp (|w.im| * |φ|) * (Real.exp (-(Λ * (Real.sin (1 / d * φ) / 2) * Real.exp (1 / d * -L))) *
      (Λ ^ (-(w.re / (1 / d))) * expInt (Real.sin (1 / d * φ) / 2) (1 / d) w.re)) +
    2 * φ * (2 * Real.exp (2 * ‖w‖ * φ) * Real.exp (-(Λ * (an / 2) * (Λ ^ (-(2 / 5 : ℝ))) ^ 2))) +
    Real.exp (|w.im| * |-φ|) * (Real.exp (-(Λ * (mG / 2) * Real.exp (f.lexp * φ))) *
      (Λ ^ (-(w.re / f.lexp)) * expInt (mG / 2) f.lexp w.re))

private theorem ray_error_terms_bound {d Lr : ℝ} {f : Phase} {w : ℂ} {n : ℕ}
    {φ mC mG mC₀ mG₀ a₀ an : ℝ} (hd0 : 0 < d) (hf : f.Good d)
    (hn0 : (0 : ℝ) < n) (hφ : 0 < φ) (hmC : mC₀ / 2 ≤ mC) (hmG : mG₀ / 2 ≤ mG) (han : a₀ ≤ an)
    (hx0n : C₀ d (Real.exp (-Lr)) f / 2 * n ≤ critPt d (Real.exp (-Lr)) f n)
    (hdD : Lam d Lr f n ^ (d * w.re + d * f.lowexp) *
      Real.exp (-(a₀ / 2 * Lam d Lr f n ^ (1 / 5 : ℝ))) ≤ 1)
    (hdG : Lam d Lr f n ^ (d * w.re - w.re / f.lexp + d * f.lowexp) *
      Real.exp (-(mG₀ / 4 * Real.exp (f.lexp * φ) * Lam d Lr f n ^ (1 : ℝ))) ≤ 1)
    (hdB : (n : ℝ) ^ f.lowexp *
      Real.exp (-(Real.sin (1 / d * φ) / 2 * Real.exp (Lr / d) * (n : ℝ) ^ (1 / d))) ≤ 1)
    (hdC : (n : ℝ) ^ f.lowexp *
      Real.exp (-(mC₀ / 4 * Real.exp (Lr / d) * (n : ℝ) ^ (1 / d))) ≤ 1) :
    critPt d (Real.exp (-Lr)) f n ^ w.re * Real.exp (w.im * (π * d / 2)) *
        ray_error_terms d Lr f w n φ mC mG an ≤
      ray_error_constant d Lr f w φ mC mG * (n : ℝ) ^ (-f.lowexp) := by
  have hC0 := C₀_pos (Real.exp_pos (-Lr)) hd0 hf
  have hx0 : 0 < critPt d (Real.exp (-Lr)) f n :=
    (show 0 < C₀ d (Real.exp (-Lr)) f / 2 * n by positivity).trans_le hx0n
  have hΛ := Lam_pos d Lr f n
  have hlow := hf.lowexp_pos
  have hcw : 0 ≤ Real.exp (w.im * (π * d / 2)) := (Real.exp_pos _).le
  have hEC := expInt_nonneg (mC / 2) (1 / d) w.re
  have hEB := expInt_nonneg (Real.sin (1 / d * φ) / 2) (1 / d) w.re
  have hEG := expInt_nonneg (mG / 2) f.lexp w.re
  have hCl : critPt d (Real.exp (-Lr)) f n ^ (-f.lowexp) ≤
      (C₀ d (Real.exp (-Lr)) f / 2) ^ (-f.lowexp) * (n : ℝ) ^ (-f.lowexp) := by
    rw [← Real.mul_rpow (by positivity) hn0.le]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hx0n (by linarith)
  have hx0L := x0_eq_Lam hd0.ne' hn0 hx0 w.re
  have hLx0 : Lam d Lr f n ^ (-(d * f.lowexp)) = critPt d (Real.exp (-Lr)) f n ^ (-f.lowexp) := by
    rw [x0_eq_Lam hd0.ne' hn0 hx0 (-f.lowexp)]; congr 1; ring
  have hTA : critPt d (Real.exp (-Lr)) f n ^ w.re *
      (2 * Real.exp (1 + 2 * π * f.mass) * (1 + 2 * π * f.mass) * Real.exp (f.lowexp * Lsd d Lr f n) *
        Real.exp (|w.im| * |φ|) * (Lam d Lr f n ^ (-((w.re + f.lowexp) / (1 / d))) *
          expInt (Real.sin (1 / d * φ)) (1 / d) (w.re + f.lowexp))) =
      2 * Real.exp (1 + 2 * π * f.mass) * (1 + 2 * π * f.mass) * Real.exp (|w.im| * |φ|) *
        expInt (Real.sin (1 / d * φ)) (1 / d) (w.re + f.lowexp) *
          (Real.exp (-Lr) ^ f.lowexp * (n : ℝ) ^ (-f.lowexp)) := by
    rw [← termA_id hd0.ne' hn0 hx0 w.re f.lowexp]; ring
  have hKr2 (c : ℝ) : Lam d Lr f n * c * Real.exp (1 / d * -Lsd d Lr f n) =
      c * Real.exp (Lr / d) * (n : ℝ) ^ (1 / d) := by
    rw [mul_comm (Lam d Lr f n) c, mul_assoc, Lam_exp_neg, exp_Kr hd0 hn0]; ring
  have hB1 := termB_id hd0.ne' hn0 hx0 w.re
  have hpos : 0 < Real.exp (Lr / d) * (n : ℝ) ^ (1 / d) := by positivity
  have hTC : critPt d (Real.exp (-Lr)) f n ^ w.re * (Real.exp (|w.im| * |φ|) *
      (Real.exp (-(Lam d Lr f n * (mC / 2) * Real.exp (1 / d * -Lsd d Lr f n))) *
        (Lam d Lr f n ^ (-(w.re / (1 / d))) * expInt (mC / 2) (1 / d) w.re))) ≤
      Real.exp (|w.im| * |φ|) * expInt (mC / 2) (1 / d) w.re * (n : ℝ) ^ (-f.lowexp) := by
    have h3 : Real.exp (-(Lam d Lr f n * (mC / 2) * Real.exp (1 / d * -Lsd d Lr f n))) ≤
        (n : ℝ) ^ (-f.lowexp) := by
      rw [hKr2]
      refine le_trans (Real.exp_le_exp.mpr ?_) (exp_le_rpow_of hn0 hdC)
      apply neg_le_neg
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) hpos.le
    calc critPt d (Real.exp (-Lr)) f n ^ w.re * (Real.exp (|w.im| * |φ|) *
        (Real.exp (-(Lam d Lr f n * (mC / 2) * Real.exp (1 / d * -Lsd d Lr f n))) *
          (Lam d Lr f n ^ (-(w.re / (1 / d))) * expInt (mC / 2) (1 / d) w.re))) =
        Real.exp (|w.im| * |φ|) * expInt (mC / 2) (1 / d) w.re *
          Real.exp (-(Lam d Lr f n * (mC / 2) * Real.exp (1 / d * -Lsd d Lr f n))) *
            (critPt d (Real.exp (-Lr)) f n ^ w.re * Lam d Lr f n ^ (-(w.re / (1 / d)))) := by ring
      _ ≤ Real.exp (|w.im| * |φ|) * expInt (mC / 2) (1 / d) w.re * (n : ℝ) ^ (-f.lowexp) := by
        rw [hB1, mul_one]; gcongr
  have hTB : critPt d (Real.exp (-Lr)) f n ^ w.re * (Real.exp (|w.im| * |φ|) *
      (Real.exp (-(Lam d Lr f n * (Real.sin (1 / d * φ) / 2) * Real.exp (1 / d * -Lsd d Lr f n))) *
        (Lam d Lr f n ^ (-(w.re / (1 / d))) * expInt (Real.sin (1 / d * φ) / 2) (1 / d) w.re))) ≤
      Real.exp (|w.im| * |φ|) * expInt (Real.sin (1 / d * φ) / 2) (1 / d) w.re *
        (n : ℝ) ^ (-f.lowexp) := by
    have h3 : Real.exp (-(Lam d Lr f n * (Real.sin (1 / d * φ) / 2) *
        Real.exp (1 / d * -Lsd d Lr f n))) ≤ (n : ℝ) ^ (-f.lowexp) := by
      rw [hKr2]; exact exp_le_rpow_of hn0 hdB
    calc critPt d (Real.exp (-Lr)) f n ^ w.re * (Real.exp (|w.im| * |φ|) *
        (Real.exp (-(Lam d Lr f n * (Real.sin (1 / d * φ) / 2) * Real.exp (1 / d * -Lsd d Lr f n))) *
          (Lam d Lr f n ^ (-(w.re / (1 / d))) * expInt (Real.sin (1 / d * φ) / 2) (1 / d) w.re))) =
        Real.exp (|w.im| * |φ|) * expInt (Real.sin (1 / d * φ) / 2) (1 / d) w.re *
          Real.exp (-(Lam d Lr f n * (Real.sin (1 / d * φ) / 2) * Real.exp (1 / d * -Lsd d Lr f n))) *
            (critPt d (Real.exp (-Lr)) f n ^ w.re * Lam d Lr f n ^ (-(w.re / (1 / d)))) := by ring
      _ ≤ Real.exp (|w.im| * |φ|) * expInt (Real.sin (1 / d * φ) / 2) (1 / d) w.re *
          (n : ℝ) ^ (-f.lowexp) := by
        rw [hB1, mul_one]; gcongr
  have hTD : critPt d (Real.exp (-Lr)) f n ^ w.re * (2 * φ * (2 * Real.exp (2 * ‖w‖ * φ) *
      Real.exp (-(Lam d Lr f n * (an / 2) * (Lam d Lr f n ^ (-(2 / 5 : ℝ))) ^ 2)))) ≤
      2 * φ * (2 * Real.exp (2 * ‖w‖ * φ)) * (C₀ d (Real.exp (-Lr)) f / 2) ^ (-f.lowexp) *
        (n : ℝ) ^ (-f.lowexp) := by
    have h6 : Real.exp (-(Lam d Lr f n * (an / 2) * (Lam d Lr f n ^ (-(2 / 5 : ℝ))) ^ 2)) ≤
        Real.exp (-(a₀ / 2 * Lam d Lr f n ^ (1 / 5 : ℝ))) := by
      rw [termD_id hΛ an]
      apply Real.exp_le_exp.mpr
      have : 0 < Lam d Lr f n ^ (1 / 5 : ℝ) := by positivity
      exact neg_le_neg (mul_le_mul_of_nonneg_right (by linarith) this.le)
    have h3 := pow_exp_le hΛ hdD
    have h0 : 0 ≤ 2 * φ * (2 * Real.exp (2 * ‖w‖ * φ)) := by positivity
    calc critPt d (Real.exp (-Lr)) f n ^ w.re * (2 * φ * (2 * Real.exp (2 * ‖w‖ * φ) *
        Real.exp (-(Lam d Lr f n * (an / 2) * (Lam d Lr f n ^ (-(2 / 5 : ℝ))) ^ 2)))) =
        2 * φ * (2 * Real.exp (2 * ‖w‖ * φ)) * (Lam d Lr f n ^ (d * w.re) *
          Real.exp (-(Lam d Lr f n * (an / 2) * (Lam d Lr f n ^ (-(2 / 5 : ℝ))) ^ 2))) := by
          rw [hx0L]; ring
      _ ≤ 2 * φ * (2 * Real.exp (2 * ‖w‖ * φ)) * (Lam d Lr f n ^ (d * w.re) *
          Real.exp (-(a₀ / 2 * Lam d Lr f n ^ (1 / 5 : ℝ)))) := by gcongr
      _ ≤ 2 * φ * (2 * Real.exp (2 * ‖w‖ * φ)) * Lam d Lr f n ^ (-(d * f.lowexp)) := by gcongr
      _ ≤ 2 * φ * (2 * Real.exp (2 * ‖w‖ * φ)) *
          ((C₀ d (Real.exp (-Lr)) f / 2) ^ (-f.lowexp) * (n : ℝ) ^ (-f.lowexp)) := by
          rw [hLx0]; gcongr
      _ = _ := by ring
  have hTG : critPt d (Real.exp (-Lr)) f n ^ w.re * (Real.exp (|w.im| * |-φ|) *
      (Real.exp (-(Lam d Lr f n * (mG / 2) * Real.exp (f.lexp * φ))) *
        (Lam d Lr f n ^ (-(w.re / f.lexp)) * expInt (mG / 2) f.lexp w.re))) ≤
      Real.exp (|w.im| * |φ|) * expInt (mG / 2) f.lexp w.re *
        (C₀ d (Real.exp (-Lr)) f / 2) ^ (-f.lowexp) * (n : ℝ) ^ (-f.lowexp) := by
    have h6 : Real.exp (-(Lam d Lr f n * (mG / 2) * Real.exp (f.lexp * φ))) ≤
        Real.exp (-(mG₀ / 4 * Real.exp (f.lexp * φ) * Lam d Lr f n ^ (1 : ℝ))) := by
      rw [Real.rpow_one]
      apply Real.exp_le_exp.mpr
      have : 0 < Lam d Lr f n * Real.exp (f.lexp * φ) := by positivity
      apply neg_le_neg
      calc mG₀ / 4 * Real.exp (f.lexp * φ) * Lam d Lr f n =
          mG₀ / 4 * (Lam d Lr f n * Real.exp (f.lexp * φ)) := by ring
        _ ≤ mG / 2 * (Lam d Lr f n * Real.exp (f.lexp * φ)) :=
          mul_le_mul_of_nonneg_right (by linarith) this.le
        _ = Lam d Lr f n * (mG / 2) * Real.exp (f.lexp * φ) := by ring
    have h3 := pow_exp_le hΛ hdG
    have hadd : Lam d Lr f n ^ (d * w.re) * Lam d Lr f n ^ (-(w.re / f.lexp)) =
        Lam d Lr f n ^ (d * w.re - w.re / f.lexp) := by
      rw [← Real.rpow_add hΛ]; ring_nf
    have h0 : 0 ≤ Real.exp (|w.im| * |φ|) * expInt (mG / 2) f.lexp w.re := by positivity
    calc critPt d (Real.exp (-Lr)) f n ^ w.re * (Real.exp (|w.im| * |-φ|) *
        (Real.exp (-(Lam d Lr f n * (mG / 2) * Real.exp (f.lexp * φ))) *
          (Lam d Lr f n ^ (-(w.re / f.lexp)) * expInt (mG / 2) f.lexp w.re))) =
        Real.exp (|w.im| * |φ|) * expInt (mG / 2) f.lexp w.re *
          ((Lam d Lr f n ^ (d * w.re) * Lam d Lr f n ^ (-(w.re / f.lexp))) *
            Real.exp (-(Lam d Lr f n * (mG / 2) * Real.exp (f.lexp * φ)))) := by
          rw [hx0L, abs_neg]; ring
      _ ≤ Real.exp (|w.im| * |φ|) * expInt (mG / 2) f.lexp w.re *
          (Lam d Lr f n ^ (d * w.re - w.re / f.lexp) *
            Real.exp (-(mG₀ / 4 * Real.exp (f.lexp * φ) * Lam d Lr f n ^ (1 : ℝ)))) := by
          rw [hadd]; gcongr
      _ ≤ Real.exp (|w.im| * |φ|) * expInt (mG / 2) f.lexp w.re * Lam d Lr f n ^ (-(d * f.lowexp)) := by
          gcongr
      _ ≤ Real.exp (|w.im| * |φ|) * expInt (mG / 2) f.lexp w.re *
          ((C₀ d (Real.exp (-Lr)) f / 2) ^ (-f.lowexp) * (n : ℝ) ^ (-f.lowexp)) := by
          rw [hLx0]; gcongr
      _ = _ := by ring
  unfold ray_error_terms ray_error_constant
  linarith only [mul_le_mul_of_nonneg_left hTA.le hcw, mul_le_mul_of_nonneg_left hTC hcw,
    mul_le_mul_of_nonneg_left hTB hcw, mul_le_mul_of_nonneg_left hTD hcw,
    mul_le_mul_of_nonneg_left hTG hcw]

private def ray_left_margin (d : ℝ) (f : Phase) (φ : ℝ) : ℝ :=
  Real.sin (φ / d) - 1 / (d * f.lexp) * Real.exp (-((f.lexp - 1 / d) * φ)) * Real.sin (f.lexp * φ)

private def ray_right_margin (d : ℝ) (f : Phase) (φ : ℝ) : ℝ :=
  1 / (d * f.lexp) * Real.sin (f.lexp * φ) - Real.exp (-((f.lexp - 1 / d) * φ)) * Real.sin (φ / d)

private theorem exists_ray_contour {d : ℝ} {f : Phase} (hd0 : 0 < d) (hdκ : 1 < d * f.lexp)
    (hκ : 0 < f.lexp) {a₀ Mbd : ℝ} (ha₀ : 0 < a₀) (hMbd : 0 ≤ Mbd) :
    ∃ φ τ : ℝ, 0 < φ ∧ φ ≤ 1 ∧ f.lexp * φ ≤ 1 / 2 ∧
      16 * Mbd * φ ≤ a₀ ∧ 0 < ray_left_margin d f φ ∧ 0 < ray_right_margin d f φ ∧
      0 < τ ∧ τ ≤ 1 ∧ τ * f.support.card ≤ ray_left_margin d f φ / 2 ∧
      τ * f.support.card ≤ ray_right_margin d f φ / 2 ∧ τ * (∑ e ∈ f.support, e ^ 2) ≤ a₀ := by
  obtain ⟨φ₁, hφ₁, hφ₁h, hang⟩ := kp_angle_log hd0 hdκ
  set φ := min φ₁ (min (1 / (2 * f.lexp)) (a₀ / (16 * Mbd + 1))) with hφdef
  have hφ : 0 < φ := lt_min hφ₁ (lt_min (by positivity) (by positivity))
  have hφh : φ ≤ 1 / 2 := (min_le_left _ _).trans hφ₁h
  have hφ1 : φ ≤ 1 := by linarith
  have hκφ : f.lexp * φ ≤ 1 / 2 := by
    have : φ ≤ 1 / (2 * f.lexp) := (min_le_right _ _).trans (min_le_left _ _)
    calc f.lexp * φ ≤ f.lexp * (1 / (2 * f.lexp)) := mul_le_mul_of_nonneg_left this hκ.le
      _ = 1 / 2 := by field_simp
  have hφa : φ ≤ a₀ / (16 * Mbd + 1) := (min_le_right _ _).trans (min_le_right _ _)
  have h16 : 16 * Mbd * φ ≤ a₀ := by
    calc 16 * Mbd * φ ≤ 16 * Mbd * (a₀ / (16 * Mbd + 1)) := by gcongr
      _ ≤ a₀ := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith
  obtain ⟨hmC₀, hmG₀⟩ := hang φ hφ (min_le_left _ _)
  set mC₀ := ray_left_margin d f φ
  set mG₀ := ray_right_margin d f φ
  have hmC₀' : 0 < mC₀ := hmC₀
  have hmG₀' : 0 < mG₀ := hmG₀
  set N := (f.support.card : ℝ) + 1 with hNdef
  have hN : 0 < N := by positivity
  set Sig2 := ∑ e ∈ f.support, e ^ 2 with hSig2def
  have hSig2 : 0 ≤ Sig2 := Finset.sum_nonneg fun e _ => sq_nonneg e
  set τ := min 1 (min (mC₀ / (2 * N)) (min (mG₀ / (2 * N)) (a₀ / (Sig2 + 1)))) with hτdef
  have hτ : 0 < τ := lt_min one_pos (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hτ1 : τ ≤ 1 := min_le_left _ _
  have hcard : (f.support.card : ℝ) ≤ N := by linarith
  have hτC : τ * f.support.card ≤ mC₀ / 2 := by
    have : τ ≤ mC₀ / (2 * N) := (min_le_right _ _).trans (min_le_left _ _)
    calc τ * f.support.card ≤ mC₀ / (2 * N) * N := mul_le_mul this hcard (by positivity) (by positivity)
      _ = mC₀ / 2 := by field_simp
  have hτG : τ * f.support.card ≤ mG₀ / 2 := by
    have : τ ≤ mG₀ / (2 * N) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    calc τ * f.support.card ≤ mG₀ / (2 * N) * N := mul_le_mul this hcard (by positivity) (by positivity)
      _ = mG₀ / 2 := by field_simp
  have hτa : τ * Sig2 ≤ a₀ := by
    have : τ ≤ a₀ / (Sig2 + 1) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    calc τ * Sig2 ≤ a₀ / (Sig2 + 1) * (Sig2 + 1) := mul_le_mul this (by linarith) hSig2 (by positivity)
      _ = a₀ := by field_simp
  exact ⟨φ, τ, hφ, hφ1, hκφ, h16, hmC₀, hmG₀, hτ, hτ1, hτC, hτG, hτa⟩

theorem rayI_split {d : ℝ} (hd : 1 < d) {f : Phase} (hf : f.Good d) (Lr : ℝ) {α : ℂ} {σ : ℝ}
    (hp0 : 0 < α.re - d * σ) :
    ∃ n0 : ℕ, ∃ K : ℝ, ∀ n : ℕ, n0 ≤ n → ∀ X : ℝ, 1 ≤ X →
      ‖RayInt f X ((Lr : ℂ) - I * π * d / 2) α d σ n (psiX f X) -
        cexp ((α - d * σ) / d * ((Lr : ℂ) - I * π * d / 2 + Real.log n)) *
          (cexp ((α - d * σ) / d * Lsd d Lr f n) * Eterm d Lr f X ((α - d * σ) / d) n)‖ ≤
        K * (n : ℝ) ^ (-f.lowexp) := by
  have hd0 : 0 < d := by linarith
  have hq : 0 < Real.exp (-Lr) := Real.exp_pos _
  set w : ℂ := (α - d * σ) / d with hwdef
  have hwre : w.re = (α.re - d * σ) / d := by
    simp [w, Complex.div_ofReal_re]
  have hw : 0 < w.re := by rw [hwre]; positivity
  have hκ : 0 < f.lexp := hf.lexp_pos
  have hdκ : 1 < d * f.lexp := hf.2.1
  have hκd : 1 / d < f.lexp := by rw [div_lt_iff₀ hd0]; linarith [mul_comm d f.lexp]
  have hκS : f.lexp ∈ f.support := hf.lexp_mem
  have hS : ∀ e ∈ f.support, 0 < e ∧ e ≤ f.lexp := fun e he => ⟨hf.2.2.2 e he, hf.le_lexp he⟩
  have hlow : 0 < f.lowexp := hf.lowexp_pos
  have hC0 : 0 < C₀ d (Real.exp (-Lr)) f := C₀_pos hq hd0 hf
  set a₀ := (d * f.lexp - 1) / (2 * d ^ 2) with ha₀def
  have ha₀ : 0 < a₀ := by
    have : 0 < d * f.lexp - 1 := by linarith
    positivity
  set B₀ := 1 / (d * f.lexp) + 1 with hB₀def
  have hB₀ : 0 < B₀ := by positivity
  set Mbd := |1 / d| ^ 3 * Real.exp (|1 / d| * 2) + ∑ e ∈ f.support, B₀ * (|e| ^ 3 * Real.exp (|e| * 2))
    with hMbddef
  have hMbd : 0 ≤ Mbd := by positivity
  obtain ⟨φ, τ, hφ, hφ1, hκφ, h16, hmC₀, hmG₀, hτ, hτ1, hτC, hτG, hτa⟩ :=
    exists_ray_contour hd0 hdκ hκ ha₀ hMbd
  set mC₀ := ray_left_margin d f φ
  set mG₀ := ray_right_margin d f φ
  have hmC₀' : 0 < mC₀ := hmC₀
  have hmG₀' : 0 < mG₀ := hmG₀
  have hτC' : τ * f.support.card ≤ mC₀ / 2 := hτC
  have hτG' : τ * f.support.card ≤ mG₀ / 2 := hτG
  have hsφ : Real.sin (1 / d * φ) = Real.sin (φ / d) := by rw [one_div_mul_eq_div]
  set mC := Real.sin (1 / d * φ) - 1 / (d * f.lexp) * Real.exp (-((f.lexp - 1 / d) * φ)) * Real.sin (f.lexp * φ) -
    τ * f.support.card with hmCdef
  set mG := 1 / (d * f.lexp) * Real.sin (f.lexp * φ) - Real.exp (-((f.lexp - 1 / d) * φ)) * Real.sin (1 / d * φ) -
    τ * f.support.card with hmGdef
  have hmC : mC₀ / 2 ≤ mC := by
    have he : mC = mC₀ - τ * f.support.card := by simp only [mC, mC₀, ray_left_margin, hsφ]
    rw [he]
    linarith only [hτC']
  have hmG : mG₀ / 2 ≤ mG := by
    have he : mG = mG₀ - τ * f.support.card := by simp only [mG, mG₀, ray_right_margin, hsφ]
    rw [he]
    linarith only [hτG']
  have hsin : 0 < Real.sin (1 / d * φ) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by
      have : 1 / d * φ ≤ 1 * 1 := mul_le_mul (by rw [div_le_one hd0]; linarith) hφ1 hφ.le zero_le_one
      linarith [Real.pi_gt_three])
  have E1 := crit_sum hq hd hf
  have E2 := bc_lead_close hq hd hf τ hτ
  have E3 := ev_x0 hq hd hf
  have E4 := eventually_ge_atTop (1 : ℝ)
  have E5 : ∀ᶠ ξ : ℝ in atTop, 2 * π * f.mass / τ ≤ Real.exp ((Lr + Real.log ξ) / d) :=
    (Real.tendsto_exp_atTop.comp ((tendsto_atTop_add_const_left _ Lr
      Real.tendsto_log_atTop).atTop_div_const hd0)).eventually_ge_atTop _
  have E6 : ∀ᶠ ξ : ℝ in atTop, Real.exp φ ≤ Real.exp (-Lr) * (C₀ d (Real.exp (-Lr)) f / 2) * ξ ^ (1 / (d * f.lexp - 1)) :=
    ((tendsto_rpow_atTop (by have : 0 < d * f.lexp - 1 := by linarith
                             positivity)).const_mul_atTop
      (by positivity)).eventually_ge_atTop _
  have E7 : ∀ᶠ ξ : ℝ in atTop, φ ^ (-(5 / 2 : ℝ)) ≤ Lam d Lr f ξ :=
    (tendsto_Lam hd hf).eventually_ge_atTop _
  have E8 : ∀ᶠ ξ : ℝ in atTop, Lam d Lr f ξ ^ (d * w.re + d * f.lowexp) *
      Real.exp (-(a₀ / 2 * Lam d Lr f ξ ^ (1 / 5 : ℝ))) ≤ 1 :=
    (tendsto_Lam hd hf).eventually (ev_decay (by positivity) (by norm_num) _)
  have E9 : ∀ᶠ ξ : ℝ in atTop, Lam d Lr f ξ ^ (d * w.re - w.re / f.lexp + d * f.lowexp) *
      Real.exp (-(mG₀ / 4 * Real.exp (f.lexp * φ) * Lam d Lr f ξ ^ (1 : ℝ))) ≤ 1 :=
    (tendsto_Lam hd hf).eventually (ev_decay (by positivity) one_pos _)
  have E10 : ∀ᶠ ξ : ℝ in atTop, ξ ^ f.lowexp *
      Real.exp (-(Real.sin (1 / d * φ) / 2 * Real.exp (Lr / d) * ξ ^ (1 / d))) ≤ 1 :=
    ev_decay (by positivity) (by positivity) _
  have E11 : ∀ᶠ ξ : ℝ in atTop, ξ ^ f.lowexp *
      Real.exp (-(mC₀ / 4 * Real.exp (Lr / d) * ξ ^ (1 / d))) ≤ 1 :=
    ev_decay (by positivity) (by positivity) _
  have hall := E1.and (E2.and (E3.and (E4.and (E5.and (E6.and (E7.and (E8.and (E9.and
    (E10.and E11)))))))))
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually hall)
  refine ⟨N0, ray_error_constant d Lr f w φ mC mG, fun n hn X hX => ?_⟩
  obtain ⟨⟨hsum, -, -, -⟩, ⟨hbκ, hblow⟩, ⟨-, hx0n, hx01, hLq⟩, hn1, hKr, hφq, hΛφ, hdD, hdG, hdB,
    hdC⟩ := hN0 n hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hnne : n ≠ 0 := by exact_mod_cast hn0.ne'
  have hx0 : 0 < critPt d (Real.exp (-Lr)) f n := by linarith
  have hΛ : 0 < Lam d Lr f n := Lam_pos d Lr f n
  set b : ℝ → ℝ := fun e => 2 * π * f e * Real.exp (e * Lsd d Lr f n) / Lam d Lr f n with hbdef
  have hb : ∀ e, b e = bc d (Real.exp (-Lr)) f n e := fun e => bsd_eq hd hf hn0 hx0 e
  have hbκ' : |b f.lexp - 1 / (d * f.lexp)| ≤ τ := by rw [hb]; exact hbκ
  have hball : ∀ e ∈ f.support, e ≠ f.lexp → |b e| ≤ τ := fun e he hne => by
    rw [hb]; exact hblow e (Finset.mem_erase.mpr ⟨hne, he⟩)
  have hbB : ∀ e ∈ f.support, |b e| ≤ B₀ := fun e he => by
    by_cases hek : e = f.lexp
    · rw [hek]
      have h1 := abs_le.mp hbκ'
      have : 0 < 1 / (d * f.lexp) := by positivity
      rw [abs_le]; constructor <;> linarith [h1.1, h1.2]
    · have : 0 < 1 / (d * f.lexp) := by positivity
      rw [hB₀def]; linarith [hball e he hek, hτ1]
  have hlowc : ∀ e ∈ f.support, e < 1 / d →
      |b e| * Real.exp ((e - 1 / d) * -Lsd d Lr f n) ≤ τ := fun e _ _ => by
    have h := hlow_eq d Lr f n e
    have hfe : |f e| ≤ f.mass := abs_le_mass f e
    have hK0 : 0 < Real.exp ((Lr + Real.log n) / d) := Real.exp_pos _
    calc |b e| * Real.exp ((e - 1 / d) * -Lsd d Lr f n)
        = 2 * π * |f e| / Real.exp ((Lr + Real.log n) / d) := h
      _ ≤ τ := by
        rw [div_le_iff₀ hK0]
        rw [div_le_iff₀ hτ] at hKr
        exact (mul_le_mul_of_nonneg_left hfe (by positivity)).trans (hKr.trans_eq (mul_comm _ _))
  have hD1 : Dk d f.support b 1 = 0 := by
    unfold Dk
    simp only [pow_one]
    rw [show ∑ e ∈ f.support, b e * e = ∑ e ∈ f.support, e * bc d (Real.exp (-Lr)) f n e from
      Finset.sum_congr rfl fun e _ => by rw [hb, mul_comm], hsum]
    ring
  set an := -Dk d f.support b 2 with handef
  have han : a₀ ≤ an := by
    have h := negDk2_ge hκS b hτ.le hκ hd0 hbκ' hball
    have : (d * f.lexp - 1) / d ^ 2 = 2 * a₀ := by rw [ha₀def]; field_simp
    linarith
  have hD2 : Dk d f.support b 2 = -an := by rw [handef, neg_neg]
  have hDiag := diagonal_im_lower hφ1 han hD1 hD2 hbB h16
  have hκπ : f.lexp * φ ≤ π := by linarith [Real.pi_gt_three]
  have hdπ : 1 / d * φ ≤ π := by
    have : 1 / d * φ ≤ 1 * 1 := mul_le_mul (by rw [div_le_one hd0]; linarith) hφ1 hφ.le zero_le_one
    linarith [Real.pi_gt_three]
  have hlead1 : b f.lexp ≤ 1 / (d * f.lexp) + τ := by linarith [(abs_le.mp hbκ').2]
  have hlead2 : 1 / (d * f.lexp) - τ ≤ b f.lexp := by linarith [(abs_le.mp hbκ').1]
  have hC : ∀ u : ℝ, -Lsd d Lr f n ≤ u → u ≤ -φ →
      mC * Real.exp (1 / d * u) ≤ (Psi d f.support b ((u : ℂ) + φ * I)).im :=
    fun u h1 h2 => ImC_bound hd0 hκS hS b hφ.le hκπ hκd hτ.le hlead1 hball hlowc u h1 h2
  have hG : ∀ u : ℝ, φ ≤ u →
      mG * Real.exp (f.lexp * u) ≤ (Psi d f.support b ((u : ℂ) + ((-φ : ℝ) : ℂ) * I)).im :=
    fun u hu => ImG_bound hd0 hκS hS b hφ.le hdπ hκπ hκd hτ.le hlead2 hball u hu
  have hφL : φ ≤ Lsd d Lr f n := by
    unfold Lsd
    rw [Real.le_log_iff_exp_le (by positivity)]
    exact hφq.trans hLq
  have hr : (0 : ℝ) ≤ Lam d Lr f n ^ (-(2 / 5 : ℝ)) := by positivity
  have hrφ : Lam d Lr f n ^ (-(2 / 5 : ℝ)) ≤ φ := by
    have h1 := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < φ ^ (-(5 / 2 : ℝ))) hΛφ
      (by norm_num : -(2 / 5 : ℝ) ≤ 0)
    rw [← Real.rpow_mul hφ.le] at h1
    norm_num at h1
    exact h1
  have hX0 : 0 < X := by linarith
  have hψ := psiX_pos hf hX0
  have hψπ : |psiX f X| < π := by
    rw [abs_of_pos hψ]
    linarith only [psiX_le_one f X, Real.pi_gt_three]
  have hc' : 0 < Lam d Lr f n * Real.sin (1 / d * min (psiX f X) φ) := by
    have hm0 : 0 < min (psiX f X) φ := lt_min hψ hφ
    have : 1 / d * min (psiX f X) φ ≤ 1 * 1 :=
      mul_le_mul (by rw [div_le_one hd0]; linarith) ((min_le_right _ _).trans hφ1) hm0.le zero_le_one
    exact mul_pos hΛ (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_gt_three]))
  have hab := iterm_abstract hf hd0 hX (Lsd d Lr f n) hΛ hw hψ hφ hφ1
    (by linarith [Real.pi_gt_three] : f.lexp * φ ≤ π / 2) hφL hr hrφ
    (by linarith : 0 < mC) (by linarith : 0 < mG) (by linarith : 0 ≤ an)
    (by positivity : 0 < Real.exp (f.lexp * Lsd d Lr f n) * (1 / (2 * X))) hc' hsin
    (h1_psiX hf hX hκφ (Lsd d Lr f n) hΛ.ne') (h2_psiX hd hf hX0 hφ hφ1 hΛ.le) hC hG hDiag
  have hRI := rayI_line f X hd0 Lr α σ hnne hψπ (Lsd d Lr f n)
  have hRI' : RayInt f X ((Lr : ℂ) - I * π * d / 2) α d σ n (psiX f X) =
      cexp (w * ((Lr : ℂ) - I * π * d / 2 + Real.log n)) * (cexp (w * Lsd d Lr f n) *
        ∫ u : ℝ, (F1 d f.lexp f.support b (Real.exp (f.lexp * Lsd d Lr f n)) X (Lam d Lr f n) w
            ((u : ℂ) + psiX f X * I) - F2 d (Lam d Lr f n) w ((u : ℂ) + psiX f X * I))) := hRI
  have hP : ‖cexp (w * ((Lr : ℂ) - I * π * d / 2 + Real.log n))‖ * ‖cexp (w * Lsd d Lr f n)‖ =
      critPt d (Real.exp (-Lr)) f n ^ w.re * Real.exp (w.im * (π * d / 2)) := by
    rw [← norm_mul]; exact norm_pref hnne hx0 w
  rw [hRI', ← mul_sub, ← mul_sub, norm_mul, norm_mul, ← mul_assoc, hP]
  refine (mul_le_mul_of_nonneg_left hab (by positivity)).trans ?_
  exact ray_error_terms_bound hd0 hf hn0 hφ hmC hmG han hx0n hdD hdG hdB hdC

end Selberg.GapTwo
