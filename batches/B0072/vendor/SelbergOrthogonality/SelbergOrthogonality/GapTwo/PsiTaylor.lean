module

public import SelbergOrthogonality.GapTwo.LogPhase

@[expose] public section

noncomputable section
open Real Complex Finset

namespace Selberg.GapTwo

theorem exp_taylor3 (x : ℂ) : ‖cexp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6)‖ ≤ ‖x‖ ^ 4 * Real.exp ‖x‖ := by
  have := Complex.norm_exp_sub_sum_le_norm_mul_exp x 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at this
  convert this using 3
  push_cast
  ring

theorem exp_taylor2 (x : ℂ) : ‖cexp x - (1 + x + x ^ 2 / 2)‖ ≤ ‖x‖ ^ 3 * Real.exp ‖x‖ := by
  have := Complex.norm_exp_sub_sum_le_norm_mul_exp x 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at this
  convert this using 3
  push_cast
  ring

def Dk (d : ℝ) (S : Finset ℝ) (b : ℝ → ℝ) (k : ℕ) : ℝ := (1 / d) ^ k - ∑ e ∈ S, b e * e ^ k

theorem sum_quad (S : Finset ℝ) (b : ℝ → ℝ) (η : ℂ) :
    ∑ e ∈ S, (b e : ℂ) * (1 + e * η + (e * η) ^ 2 / 2) =
      ((∑ e ∈ S, b e : ℝ) : ℂ) + ((∑ e ∈ S, b e * e : ℝ) : ℂ) * η +
        ((∑ e ∈ S, b e * e ^ 2 : ℝ) : ℂ) * η ^ 2 / 2 := by
  have h : ∀ e ∈ S, (b e : ℂ) * (1 + e * η + (e * η) ^ 2 / 2) =
      (b e : ℂ) + ((b e * e : ℝ) : ℂ) * η + ((b e * e ^ 2 : ℝ) : ℂ) * η ^ 2 / 2 := by
    intro e _; push_cast; ring
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.sum_div, ← Finset.sum_mul]
  push_cast
  ring

theorem T2_eq (d : ℝ) (S : Finset ℝ) (b : ℝ → ℝ) (η : ℂ) :
    (1 + ((1 / d : ℝ) : ℂ) * η + (((1 / d : ℝ) : ℂ) * η) ^ 2 / 2) -
        ∑ e ∈ S, (b e : ℂ) * (1 + e * η + (e * η) ^ 2 / 2) =
      (Dk d S b 0 : ℂ) + (Dk d S b 1 : ℂ) * η + (Dk d S b 2 : ℂ) * η ^ 2 / 2 := by
  rw [sum_quad]
  unfold Dk
  simp only [pow_zero, mul_one, pow_one]
  push_cast
  ring

theorem Psi_taylor2 (d : ℝ) (S : Finset ℝ) (b : ℝ → ℝ) (η : ℂ) :
    ‖Psi d S b η - ((Dk d S b 0 : ℂ) + (Dk d S b 1 : ℂ) * η + (Dk d S b 2 : ℂ) * η ^ 2 / 2)‖ ≤
      (|1 / d| ^ 3 * Real.exp (|1 / d| * ‖η‖) +
        ∑ e ∈ S, |b e| * (|e| ^ 3 * Real.exp (|e| * ‖η‖))) * ‖η‖ ^ 3 := by
  rw [← T2_eq]
  have e1 : Psi d S b η - ((1 + ((1 / d : ℝ) : ℂ) * η + (((1 / d : ℝ) : ℂ) * η) ^ 2 / 2) -
        ∑ e ∈ S, (b e : ℂ) * (1 + e * η + (e * η) ^ 2 / 2)) =
      (cexp (((1 / d : ℝ) : ℂ) * η) - (1 + ((1 / d : ℝ) : ℂ) * η + (((1 / d : ℝ) : ℂ) * η) ^ 2 / 2)) -
        ∑ e ∈ S, (b e : ℂ) * (cexp (e * η) - (1 + e * η + (e * η) ^ 2 / 2)) := by
    unfold Psi
    rw [show η / (d : ℂ) = ((1 / d : ℝ) : ℂ) * η by push_cast; ring]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  rw [e1]
  refine (norm_sub_le _ _).trans ?_
  have hx (c : ℝ) : ‖cexp ((c : ℂ) * η) - (1 + c * η + (c * η) ^ 2 / 2)‖ ≤
      |c| ^ 3 * Real.exp (|c| * ‖η‖) * ‖η‖ ^ 3 := by
    have := exp_taylor2 ((c : ℂ) * η)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at this
    calc _ ≤ (|c| * ‖η‖) ^ 3 * Real.exp (|c| * ‖η‖) := this
      _ = _ := by ring
  have h2 : ‖∑ e ∈ S, (b e : ℂ) * (cexp (e * η) - (1 + e * η + (e * η) ^ 2 / 2))‖ ≤
      ∑ e ∈ S, |b e| * (|e| ^ 3 * Real.exp (|e| * ‖η‖)) * ‖η‖ ^ 3 := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun e _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |b e| * ‖cexp (e * η) - (1 + e * η + (e * η) ^ 2 / 2)‖
        ≤ |b e| * (|e| ^ 3 * Real.exp (|e| * ‖η‖) * ‖η‖ ^ 3) := by gcongr; exact hx e
      _ = _ := by ring
  have h1 := hx (1 / d)
  rw [add_mul, Finset.sum_mul]
  linarith

theorem sum_cubic (S : Finset ℝ) (b : ℝ → ℝ) (η : ℂ) :
    ∑ e ∈ S, (b e : ℂ) * (1 + e * η + (e * η) ^ 2 / 2 + (e * η) ^ 3 / 6) =
      ((∑ e ∈ S, b e : ℝ) : ℂ) + ((∑ e ∈ S, b e * e : ℝ) : ℂ) * η +
        ((∑ e ∈ S, b e * e ^ 2 : ℝ) : ℂ) * η ^ 2 / 2 + ((∑ e ∈ S, b e * e ^ 3 : ℝ) : ℂ) * η ^ 3 / 6 := by
  have h : ∀ e ∈ S, (b e : ℂ) * (1 + e * η + (e * η) ^ 2 / 2 + (e * η) ^ 3 / 6) =
      (b e : ℂ) + ((b e * e : ℝ) : ℂ) * η + ((b e * e ^ 2 : ℝ) : ℂ) * η ^ 2 / 2 +
        ((b e * e ^ 3 : ℝ) : ℂ) * η ^ 3 / 6 := by
    intro e _; push_cast; ring
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.sum_div, ← Finset.sum_mul, ← Finset.sum_div, ← Finset.sum_mul]
  push_cast
  ring

theorem T3_eq (d : ℝ) (S : Finset ℝ) (b : ℝ → ℝ) (η : ℂ) :
    (1 + ((1 / d : ℝ) : ℂ) * η + (((1 / d : ℝ) : ℂ) * η) ^ 2 / 2 + (((1 / d : ℝ) : ℂ) * η) ^ 3 / 6) -
        ∑ e ∈ S, (b e : ℂ) * (1 + e * η + (e * η) ^ 2 / 2 + (e * η) ^ 3 / 6) =
      (Dk d S b 0 : ℂ) + (Dk d S b 1 : ℂ) * η + (Dk d S b 2 : ℂ) * η ^ 2 / 2 +
        (Dk d S b 3 : ℂ) * η ^ 3 / 6 := by
  rw [sum_cubic]
  unfold Dk
  simp only [pow_zero, mul_one, pow_one]
  push_cast
  ring

theorem Psi_taylor3 (d : ℝ) (S : Finset ℝ) (b : ℝ → ℝ) (η : ℂ) :
    ‖Psi d S b η - ((Dk d S b 0 : ℂ) + (Dk d S b 1 : ℂ) * η + (Dk d S b 2 : ℂ) * η ^ 2 / 2 +
        (Dk d S b 3 : ℂ) * η ^ 3 / 6)‖ ≤
      (|1 / d| ^ 4 * Real.exp (|1 / d| * ‖η‖) +
        ∑ e ∈ S, |b e| * (|e| ^ 4 * Real.exp (|e| * ‖η‖))) * ‖η‖ ^ 4 := by
  rw [← T3_eq]
  have e1 : Psi d S b η - ((1 + ((1 / d : ℝ) : ℂ) * η + (((1 / d : ℝ) : ℂ) * η) ^ 2 / 2 +
        (((1 / d : ℝ) : ℂ) * η) ^ 3 / 6) -
        ∑ e ∈ S, (b e : ℂ) * (1 + e * η + (e * η) ^ 2 / 2 + (e * η) ^ 3 / 6)) =
      (cexp (((1 / d : ℝ) : ℂ) * η) - (1 + ((1 / d : ℝ) : ℂ) * η + (((1 / d : ℝ) : ℂ) * η) ^ 2 / 2 +
        (((1 / d : ℝ) : ℂ) * η) ^ 3 / 6)) -
        ∑ e ∈ S, (b e : ℂ) * (cexp (e * η) - (1 + e * η + (e * η) ^ 2 / 2 + (e * η) ^ 3 / 6)) := by
    unfold Psi
    rw [show η / (d : ℂ) = ((1 / d : ℝ) : ℂ) * η by push_cast; ring]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  rw [e1]
  refine (norm_sub_le _ _).trans ?_
  have hx (c : ℝ) : ‖cexp ((c : ℂ) * η) - (1 + c * η + (c * η) ^ 2 / 2 + (c * η) ^ 3 / 6)‖ ≤
      |c| ^ 4 * Real.exp (|c| * ‖η‖) * ‖η‖ ^ 4 := by
    have := exp_taylor3 ((c : ℂ) * η)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at this
    calc _ ≤ (|c| * ‖η‖) ^ 4 * Real.exp (|c| * ‖η‖) := this
      _ = _ := by ring
  have h2 : ‖∑ e ∈ S, (b e : ℂ) * (cexp (e * η) - (1 + e * η + (e * η) ^ 2 / 2 + (e * η) ^ 3 / 6))‖ ≤
      ∑ e ∈ S, |b e| * (|e| ^ 4 * Real.exp (|e| * ‖η‖)) * ‖η‖ ^ 4 := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun e _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |b e| * ‖cexp (e * η) - (1 + e * η + (e * η) ^ 2 / 2 + (e * η) ^ 3 / 6)‖
        ≤ |b e| * (|e| ^ 4 * Real.exp (|e| * ‖η‖) * ‖η‖ ^ 4) := by gcongr; exact hx e
      _ = _ := by ring
  have h1 := hx (1 / d)
  rw [add_mul, Finset.sum_mul]
  linarith

def Mtay4 (d : ℝ) (S : Finset ℝ) (b : ℝ → ℝ) (R : ℝ) : ℝ :=
  |1 / d| ^ 4 * Real.exp (|1 / d| * R) + ∑ e ∈ S, |b e| * (|e| ^ 4 * Real.exp (|e| * R))

theorem Psi_gauss_form (d : ℝ) (S : Finset ℝ) (b : ℝ → ℝ) {a : ℝ} (h1 : Dk d S b 1 = 0)
    (h2 : Dk d S b 2 = -a) {t : ℝ} (ht : |t| ≤ 1) :
    ‖(Psi d S b ((1 - I) * t) - (Dk d S b 0 : ℂ)) -
        (-(a : ℂ) * ((1 - I) * t) ^ 2 / 2 + ((Dk d S b 3 / 6 : ℝ) : ℂ) * ((1 - I) * t) ^ 3)‖ ≤
      16 * Mtay4 d S b 2 * t ^ 4 := by
  have hT := Psi_taylor3 d S b ((1 - I) * t)
  rw [h1, h2] at hT
  have hγ : ‖(1 - I) * (t : ℂ)‖ ≤ 2 * |t| := by
    calc ‖(1 - I) * (t : ℂ)‖ = ‖(1 : ℂ) - I‖ * |t| := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ (‖(1 : ℂ)‖ + ‖I‖) * |t| := by gcongr; exact norm_sub_le _ _
      _ = 2 * |t| := by rw [norm_one, Complex.norm_I]; ring
  have hγ2 : ‖(1 - I) * (t : ℂ)‖ ≤ 2 := hγ.trans (by linarith)
  have hM : |1 / d| ^ 4 * Real.exp (|1 / d| * ‖(1 - I) * (t : ℂ)‖) +
      ∑ e ∈ S, |b e| * (|e| ^ 4 * Real.exp (|e| * ‖(1 - I) * (t : ℂ)‖)) ≤ Mtay4 d S b 2 := by
    unfold Mtay4
    gcongr with e he
  have h4 : ‖(1 - I) * (t : ℂ)‖ ^ 4 ≤ 16 * t ^ 4 := by
    calc ‖(1 - I) * (t : ℂ)‖ ^ 4 ≤ (2 * |t|) ^ 4 := by gcongr
      _ = 16 * t ^ 4 := by rw [mul_pow, pow_abs]; norm_num [abs_of_nonneg (by positivity : (0:ℝ) ≤ t ^ 4)]
  have hM0 : 0 ≤ Mtay4 d S b 2 := by unfold Mtay4; positivity
  have heq : (Psi d S b ((1 - I) * t) - (Dk d S b 0 : ℂ)) -
      (-(a : ℂ) * ((1 - I) * t) ^ 2 / 2 + ((Dk d S b 3 / 6 : ℝ) : ℂ) * ((1 - I) * t) ^ 3) =
      Psi d S b ((1 - I) * t) - ((Dk d S b 0 : ℂ) + ((0 : ℝ) : ℂ) * ((1 - I) * t) +
        ((-a : ℝ) : ℂ) * ((1 - I) * t) ^ 2 / 2 + (Dk d S b 3 : ℂ) * ((1 - I) * t) ^ 3 / 6) := by
    push_cast; ring
  rw [heq]
  calc _ ≤ _ := hT
    _ ≤ Mtay4 d S b 2 * (16 * t ^ 4) := mul_le_mul hM h4 (by positivity) hM0
    _ = 16 * Mtay4 d S b 2 * t ^ 4 := by ring

end Selberg.GapTwo
