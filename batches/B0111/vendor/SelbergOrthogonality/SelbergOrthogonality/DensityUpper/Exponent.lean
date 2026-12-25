module

public import SelbergOrthogonality.DensityUpper.Growth
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section
open Real Filter
namespace Selberg

theorem PB.mono_eq {f : ℝ → ℝ} {α β : ℝ} (hf : PB f α) (h : α = β) : PB f β := h ▸ hf

theorem PB.add' {f g : ℝ → ℝ} {α β γ : ℝ} (hf : PB f α) (hg : PB g β) (hα : α ≤ γ) (hβ : β ≤ γ) :
    PB (fun T => f T + g T) γ :=
  (hf.mono hα).add (hg.mono hβ)

theorem PB.ceilLog {D η : ℝ} (hD : 0 ≤ D) (hη : 0 < η) :
    PB (fun T => ((⌈D * Real.log T⌉₊ + 3 : ℕ) : ℝ)) η := by
  have hg : PB (fun T => D * Real.log T + 4) η :=
    ((PB.const D).mul (PB.log hη)).add' ((PB.const 4)) (by linarith) hη.le
  refine hg.of_le' ?_
  filter_upwards [eventually_ge_atTop 1] with T hT
  have hl : 0 ≤ D * Real.log T := mul_nonneg hD (Real.log_nonneg hT)
  rw [abs_of_nonneg (by positivity)]
  have := Nat.ceil_lt_add_one hl
  push_cast
  linarith

theorem PB.rpowConst (c γ : ℝ) : PB (fun T => c * T ^ γ) γ :=
  ((PB.const c).mul (PB.rpow γ)).mono_eq (zero_add γ)

theorem PB.sixXY (b D γ : ℝ) :
    PB (fun T => (6 * T ^ b * T ^ (D / 2)) ^ γ) ((b + D / 2) * γ) := by
  refine (PB.rpowConst ((6 : ℝ) ^ γ) ((b + D / 2) * γ)).of_le ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  rw [mul_assoc, ← Real.rpow_add hT, Real.mul_rpow (by norm_num) (by positivity),
    ← Real.rpow_mul hT.le]

theorem PB.window {D η : ℝ} (hD : 0 ≤ D) (hη : 0 < η) :
    PB (fun T => 4 * ((⌈D * Real.log T⌉₊ + 3 : ℕ) : ℝ) / Real.exp (-(η * Real.log T))) (2 * η) := by
  have h := (((PB.const 4).mul (PB.ceilLog hD hη)).mul (PB.rpow η)).mono_eq (by ring : 0 + η + η = 2 * η)
  refine h.of_le ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  apply le_of_eq
  congr 1
  rw [div_eq_mul_inv, ← Real.exp_neg, neg_neg, Real.rpow_def_of_pos hT, mul_comm (Real.log T) η]

theorem PB.logAffine {η : ℝ} (hη : 0 < η) : PB (fun T => Real.log (4 + 4 * T)) η := by
  refine ((PB.log hη).comp_mul (c := 8) (by norm_num)).of_le ?_
  filter_upwards [eventually_ge_atTop 1] with T hT
  rw [abs_of_nonneg (Real.log_nonneg (by linarith)),
    abs_of_nonneg (Real.log_nonneg (by linarith))]
  exact Real.log_le_log (by linarith) (by linarith)

theorem growth_bound {K₀ Cg C₁ Kp Cμ D u σ b η : ℝ} {kg kmax : ℕ} (hCg : 0 ≤ Cg)
    (hCμ : 0 ≤ Cμ) (hD : 3 ≤ D) (huσ : u < σ) (hσ : σ ≤ 1) (hDu : D * (1 - u) < 1) (hb : 0 < b)
    (hb2 : b ≤ 1 / 2) (hη : 0 < η) :
    PB (fun T => K₀ * Real.log (4 + 4 * T) *
      ((2 - u) * (C₁ * (T ^ (D * (1 - u) + η) + 1) /
          (Real.exp (-(η * Real.log T)) / (2 * ((Cμ + 1) * (T ^ b + 1) ^ 2))) ^ 2 +
        ((⌈D * Real.log T⌉₊ + 3 : ℕ) : ℝ) *
          (Kp * Real.log (2 * T) *
            ((6 * T ^ b * T ^ (D / 2)) ^ (2 * (1 - u) + η) *
                (4 * ((⌈D * Real.log T⌉₊ + 3 : ℕ) : ℝ) / Real.exp (-(η * Real.log T))) ^
                  (2 * (kmax + 1)) +
              T ^ (3 * (1 - u)) * (6 * T ^ b * T ^ (D / 2)) ^ (3 * η) *
                (4 * ((⌈D * Real.log T⌉₊ + 3 : ℕ) : ℝ) / Real.exp (-(η * Real.log T))) ^
                  (6 * (kmax + 1)))))) /
      (π * ((σ - u) / 2) ^ 2 * (η * Real.log T) /
        (Real.log (Cg * (1 + 4 * T) ^ kg * ((Cμ + 1) * (T ^ b + 1) ^ 2) + 1) + η * Real.log T)))
      (D * (1 - u) + 4 * b + (10 + 4 * D + 12 * ((kmax : ℝ) + 1)) * η) := by
  have ha0 : 0 < 1 - u := by linarith
  have ha3 : 3 * (1 - u) < 1 := by nlinarith
  have hD0 : 0 ≤ D := by linarith
  have hk : (0 : ℝ) ≤ kmax := Nat.cast_nonneg _
  have hW := PB.window hD0 hη
  have hX1 := (PB.sixXY b D (2 * (1 - u) + η)).mul
    (hW.pow (2 * (kmax + 1)))
  have hX2 := ((PB.rpow (3 * (1 - u))).mul
    (PB.sixXY b D (3 * η))).mul (hW.pow (6 * (kmax + 1)))
  have hX := hX1.add' hX2
    (γ := D * (1 - u) + b + (2 + 2 * D + 12 * ((kmax : ℝ) + 1)) * η)
    (by
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left ha3.le hb.le, mul_nonneg hb.le hη.le,
        mul_nonneg hD0 hη.le, mul_nonneg hk hη.le])
    (by
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right hD ha0.le, mul_nonneg hb.le hη.le,
        mul_nonneg hD0 hη.le, mul_nonneg hk hη.le])
  have hB₂ := ((PB.const Kp).mul ((PB.log hη).comp_mul two_pos)).mul hX
  have hJB := (PB.ceilLog hD0 hη).mul hB₂
  have hIbd : PB (fun T => C₁ * (T ^ (D * (1 - u) + η) + 1)) (0 + (D * (1 - u) + η)) :=
    (PB.const C₁).mul ((PB.rpow _).add' (PB.const 1) le_rfl (by positivity))
  have hMB : PB (fun T => (Cμ + 1) * (T ^ b + 1) ^ 2) (0 + ((2 : ℕ) : ℝ) * b) :=
    (PB.const _).mul (((PB.rpow b).add' (PB.const 1) le_rfl hb.le).pow 2)
  have hfirst : PB (fun T => C₁ * (T ^ (D * (1 - u) + η) + 1) /
      (Real.exp (-(η * Real.log T)) / (2 * ((Cμ + 1) * (T ^ b + 1) ^ 2))) ^ 2)
      (D * (1 - u) + 4 * b + 3 * η) := by
    have := hIbd.mul (((PB.const 4).mul (hMB.pow 2)).mul (PB.rpow (2 * η)))
    refine (this.mono_eq (β := D * (1 - u) + 4 * b + 3 * η) (by push_cast; ring)).of_le ?_
    filter_upwards [eventually_gt_atTop 0] with T hT
    apply le_of_eq
    congr 1
    have he : Real.exp (-(η * Real.log T)) = (T ^ η)⁻¹ := by
      rw [Real.exp_neg, Real.rpow_def_of_pos hT, mul_comm]
    have h2 : T ^ (2 * η) = (T ^ η) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hT.le]
      ring_nf
    have hTη : 0 < T ^ η := Real.rpow_pos_of_pos hT η
    have hM : 0 < (Cμ + 1) * (T ^ b + 1) ^ 2 := by positivity
    rw [he, h2]
    field_simp
    ring
  have hsum := hfirst.add' hJB
    (γ := D * (1 - u) + 4 * b + (4 + 2 * D + 12 * ((kmax : ℝ) + 1)) * η)
    (by nlinarith [mul_nonneg hD0 hη.le, mul_nonneg hk hη.le])
    (by nlinarith [mul_nonneg hD0 hη.le, mul_nonneg hk hη.le])
  have hV := (PB.const (2 - u)).mul hsum
  have hlog4 := PB.logAffine hη
  set r := (σ - u) / 2 with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  set C₂ := 4 * 5 ^ kg * Cg * (Cμ + 1) with hC₂
  have hC₂0 : 0 ≤ C₂ := by positivity
  have hden : PB (fun T => 1 / (π * r ^ 2 * (η * Real.log T) /
      (Real.log (Cg * (1 + 4 * T) ^ kg * ((Cμ + 1) * (T ^ b + 1) ^ 2) + 1) + η * Real.log T))) 0 := by
    refine (PB.const ((kg + 2 + η) / (π * r ^ 2 * η))).of_le' ?_
    filter_upwards [eventually_ge_atTop (max 2 (C₂ + 1))] with T hT
    have hT2 : 2 ≤ T := le_of_max_le_left hT
    have hTC : C₂ + 1 ≤ T := le_of_max_le_right hT
    have hlT : 0 < Real.log T := Real.log_pos (by linarith)
    have hTb : 1 ≤ T ^ b := Real.one_le_rpow (by linarith) hb.le
    have hTb2 : T ^ b * T ^ b ≤ T := by
      rw [← Real.rpow_add (by linarith)]
      calc T ^ (b + b) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ = T := Real.rpow_one T
    have h1 : (1 + 4 * T) ^ kg ≤ 5 ^ kg * T ^ kg := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith) kg
    have h2 : (T ^ b + 1) ^ 2 ≤ 4 * T := by nlinarith
    have h3 : Cg * (1 + 4 * T) ^ kg * ((Cμ + 1) * (T ^ b + 1) ^ 2) ≤ C₂ * T ^ (kg + 1) := by
      calc Cg * (1 + 4 * T) ^ kg * ((Cμ + 1) * (T ^ b + 1) ^ 2)
          ≤ Cg * (5 ^ kg * T ^ kg) * ((Cμ + 1) * (4 * T)) := by gcongr
        _ = C₂ * T ^ (kg + 1) := by rw [hC₂, pow_succ]; ring
    have h4 : 1 ≤ T ^ (kg + 1) := one_le_pow₀ (by linarith)
    have h5 : Cg * (1 + 4 * T) ^ kg * ((Cμ + 1) * (T ^ b + 1) ^ 2) + 1 ≤ T ^ (kg + 2) := by
      calc _ ≤ C₂ * T ^ (kg + 1) + T ^ (kg + 1) := by linarith
        _ = (C₂ + 1) * T ^ (kg + 1) := by ring
        _ ≤ T * T ^ (kg + 1) := mul_le_mul_of_nonneg_right hTC (by positivity)
        _ = T ^ (kg + 2) := by rw [← pow_succ']
    have hpos : 0 < Cg * (1 + 4 * T) ^ kg * ((Cμ + 1) * (T ^ b + 1) ^ 2) + 1 := by
      have : 0 ≤ Cg * (1 + 4 * T) ^ kg * ((Cμ + 1) * (T ^ b + 1) ^ 2) := by
        have : 0 ≤ 1 + 4 * T := by linarith
        positivity
      linarith
    have hL : Real.log (Cg * (1 + 4 * T) ^ kg * ((Cμ + 1) * (T ^ b + 1) ^ 2) + 1) ≤
        ((kg : ℝ) + 2) * Real.log T := by
      have := Real.log_le_log hpos h5
      rw [Real.log_pow] at this
      push_cast at this
      exact this
    have hL0 : 0 ≤ Real.log (Cg * (1 + 4 * T) ^ kg * ((Cμ + 1) * (T ^ b + 1) ^ 2) + 1) :=
      Real.log_nonneg (by
        have : 0 ≤ 1 + 4 * T := by linarith
        have : 0 ≤ Cg * (1 + 4 * T) ^ kg * ((Cμ + 1) * (T ^ b + 1) ^ 2) := by positivity
        linarith)
    have hπ : 0 < π * r ^ 2 * η := by positivity
    rw [abs_of_nonneg (by positivity), one_div_div, div_le_div_iff₀ (by positivity) hπ]
    have := mul_le_mul_of_nonneg_left hL hπ.le
    nlinarith
  have hfinal := (((PB.const K₀).mul hlog4).mul hV).mul hden
  refine (hfinal.mono (by nlinarith [mul_nonneg hD0 hη.le, mul_nonneg hk hη.le])).of_le ?_
  filter_upwards with T
  rw [div_eq_mul_one_div]

end Selberg
