module

public import SelbergOrthogonality.GapTwo.PsiTaylor

@[expose] public section

noncomputable section
open Real Complex Finset

namespace Selberg.GapTwo

theorem sum_ite_bound (S : Finset ℝ) {κ : ℝ} (hκS : κ ∈ S) (g : ℝ → ℝ) (A τ : ℝ)
    (h : ∀ e ∈ S, g e ≤ (if e = κ then A else 0) + τ) : ∑ e ∈ S, g e ≤ A + τ * S.card := by
  calc ∑ e ∈ S, g e ≤ ∑ e ∈ S, ((if e = κ then A else 0) + τ) := Finset.sum_le_sum h
    _ = A + τ * S.card := by
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' S κ (fun _ => A), ite_eq_left hκS,
        Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem ImC_bound {d κ : ℝ} (hd : 0 < d) {S : Finset ℝ} (hκS : κ ∈ S)
    (hS : ∀ e ∈ S, 0 < e ∧ e ≤ κ) (b : ℝ → ℝ) {φ τ uc : ℝ} (hφ : 0 ≤ φ) (hκφ : κ * φ ≤ π)
    (hβ : 1 / d < κ) (hτ : 0 ≤ τ) (hlead : b κ ≤ 1 / (d * κ) + τ)
    (hall : ∀ e ∈ S, e ≠ κ → |b e| ≤ τ)
    (hlow : ∀ e ∈ S, e < 1 / d → |b e| * Real.exp ((e - 1 / d) * uc) ≤ τ) (u : ℝ)
    (hu1 : uc ≤ u) (hu2 : u ≤ -φ) :
    (Real.sin (1 / d * φ) - 1 / (d * κ) * Real.exp (-((κ - 1 / d) * φ)) * Real.sin (κ * φ) -
        τ * S.card) * Real.exp (1 / d * u) ≤ (Psi d S b ((u : ℂ) + φ * I)).im := by
  rw [Psi_im]
  have hκ : 0 < κ := (hS κ hκS).1
  have hsκ0 : 0 ≤ Real.sin (κ * φ) := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) hκφ
  have hsplit : ∑ e ∈ S, b e * (Real.exp (e * u) * Real.sin (e * φ)) =
      Real.exp (1 / d * u) * ∑ e ∈ S, b e * Real.exp ((e - 1 / d) * u) * Real.sin (e * φ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [show e * u = 1 / d * u + (e - 1 / d) * u by ring, Real.exp_add]
    ring
  have hterm : ∀ e ∈ S, b e * Real.exp ((e - 1 / d) * u) * Real.sin (e * φ) ≤
      (if e = κ then 1 / (d * κ) * Real.exp (-((κ - 1 / d) * φ)) * Real.sin (κ * φ) else 0) + τ := by
    intro e he
    have hE := Real.exp_pos ((e - 1 / d) * u)
    by_cases hek : e = κ
    · subst hek
      rw [ite_eq_left rfl]
      have h1 : Real.exp ((e - 1 / d) * u) ≤ Real.exp (-((e - 1 / d) * φ)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have h2 : Real.exp (-((e - 1 / d) * φ)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have h3 := Real.sin_le_one (e * φ)
      calc b e * Real.exp ((e - 1 / d) * u) * Real.sin (e * φ)
          ≤ (1 / (d * e) + τ) * Real.exp ((e - 1 / d) * u) * Real.sin (e * φ) := by gcongr
        _ ≤ (1 / (d * e) + τ) * Real.exp (-((e - 1 / d) * φ)) * Real.sin (e * φ) := by gcongr
        _ = 1 / (d * e) * Real.exp (-((e - 1 / d) * φ)) * Real.sin (e * φ) +
              τ * (Real.exp (-((e - 1 / d) * φ)) * Real.sin (e * φ)) := by ring
        _ ≤ 1 / (d * e) * Real.exp (-((e - 1 / d) * φ)) * Real.sin (e * φ) + τ * 1 := by
            gcongr
            calc Real.exp (-((e - 1 / d) * φ)) * Real.sin (e * φ) ≤ 1 * 1 := by
                  gcongr
              _ = 1 := one_mul 1
        _ = _ := by ring
    · rw [ite_eq_right hek, zero_add]
      have hs := Real.abs_sin_le_one (e * φ)
      have hle : b e * Real.exp ((e - 1 / d) * u) * Real.sin (e * φ) ≤
          |b e| * Real.exp ((e - 1 / d) * u) := by
        calc b e * Real.exp ((e - 1 / d) * u) * Real.sin (e * φ)
            ≤ |b e * Real.exp ((e - 1 / d) * u) * Real.sin (e * φ)| := le_abs_self _
          _ = |b e| * Real.exp ((e - 1 / d) * u) * |Real.sin (e * φ)| := by
              rw [abs_mul, abs_mul, abs_of_pos hE]
          _ ≤ |b e| * Real.exp ((e - 1 / d) * u) * 1 := by gcongr
          _ = _ := mul_one _
      refine hle.trans ?_
      rcases lt_or_ge e (1 / d) with hel | heg
      · refine le_trans ?_ (hlow e he hel)
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (abs_nonneg _)
      · have : Real.exp ((e - 1 / d) * u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        calc |b e| * Real.exp ((e - 1 / d) * u) ≤ |b e| * 1 := by gcongr
          _ ≤ τ := by rw [mul_one]; exact hall e he hek
  have hsum := sum_ite_bound S hκS _ _ τ hterm
  rw [hsplit]
  have hE := Real.exp_pos (1 / d * u)
  nlinarith

theorem ImG_bound {d κ : ℝ} (hd : 0 < d) {S : Finset ℝ} (hκS : κ ∈ S)
    (hS : ∀ e ∈ S, 0 < e ∧ e ≤ κ) (b : ℝ → ℝ) {φ τ : ℝ} (hφ : 0 ≤ φ) (hdφ : 1 / d * φ ≤ π)
    (hκφ : κ * φ ≤ π)
    (hβ : 1 / d < κ) (hτ : 0 ≤ τ) (hlead : 1 / (d * κ) - τ ≤ b κ)
    (hall : ∀ e ∈ S, e ≠ κ → |b e| ≤ τ) (u : ℝ) (hu : φ ≤ u) :
    (1 / (d * κ) * Real.sin (κ * φ) - Real.exp (-((κ - 1 / d) * φ)) * Real.sin (1 / d * φ) -
        τ * S.card) * Real.exp (κ * u) ≤ (Psi d S b ((u : ℂ) + ((-φ : ℝ) : ℂ) * I)).im := by
  rw [Psi_im]
  have hκ : 0 < κ := (hS κ hκS).1
  have hsd0 : 0 ≤ Real.sin (1 / d * φ) := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) hdφ
  have hsplit : Real.exp (1 / d * u) * Real.sin (1 / d * -φ) -
      ∑ e ∈ S, b e * (Real.exp (e * u) * Real.sin (e * -φ)) =
      Real.exp (κ * u) * (-(Real.exp (-((κ - 1 / d) * u)) * Real.sin (1 / d * φ)) +
        ∑ e ∈ S, b e * Real.exp ((e - κ) * u) * Real.sin (e * φ)) := by
    rw [mul_add, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · rw [show 1 / d * u = κ * u + -((κ - 1 / d) * u) by ring, Real.exp_add, mul_neg, Real.sin_neg]
      ring
    · refine Finset.sum_congr rfl fun e _ => ?_
      rw [show e * u = κ * u + (e - κ) * u by ring, Real.exp_add, mul_neg, Real.sin_neg]
      ring
  have hterm : ∀ e ∈ S, -(b e * Real.exp ((e - κ) * u) * Real.sin (e * φ)) ≤
      (if e = κ then -(1 / (d * κ) * Real.sin (κ * φ)) else 0) + τ := by
    intro e he
    have hE := Real.exp_pos ((e - κ) * u)
    by_cases hek : e = κ
    · subst hek
      rw [ite_eq_left rfl, sub_self, zero_mul, Real.exp_zero, mul_one]
      have hs1 := Real.sin_le_one (e * φ)
      have hs0 : 0 ≤ Real.sin (e * φ) := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) hκφ
      nlinarith
    · rw [ite_eq_right hek, zero_add]
      have hs := Real.abs_sin_le_one (e * φ)
      have hle : -(b e * Real.exp ((e - κ) * u) * Real.sin (e * φ)) ≤
          |b e| * Real.exp ((e - κ) * u) := by
        calc -(b e * Real.exp ((e - κ) * u) * Real.sin (e * φ))
            ≤ |b e * Real.exp ((e - κ) * u) * Real.sin (e * φ)| := neg_le_abs _
          _ = |b e| * Real.exp ((e - κ) * u) * |Real.sin (e * φ)| := by
              rw [abs_mul, abs_mul, abs_of_pos hE]
          _ ≤ |b e| * Real.exp ((e - κ) * u) * 1 := by gcongr
          _ = _ := mul_one _
      have hek' : e < κ := lt_of_le_of_ne (hS e he).2 hek
      have : Real.exp ((e - κ) * u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      calc -(b e * Real.exp ((e - κ) * u) * Real.sin (e * φ)) ≤ |b e| * Real.exp ((e - κ) * u) := hle
        _ ≤ |b e| * 1 := by gcongr
        _ ≤ τ := by rw [mul_one]; exact hall e he hek
  have hsum := sum_ite_bound S hκS _ _ τ hterm
  rw [Finset.sum_neg_distrib] at hsum
  have hmono : Real.exp (-((κ - 1 / d) * u)) ≤ Real.exp (-((κ - 1 / d) * φ)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  rw [hsplit]
  have hE := Real.exp_pos (κ * u)
  have hb : 1 / (d * κ) * Real.sin (κ * φ) - Real.exp (-((κ - 1 / d) * φ)) * Real.sin (1 / d * φ) -
      τ * S.card ≤ -(Real.exp (-((κ - 1 / d) * u)) * Real.sin (1 / d * φ)) +
        ∑ e ∈ S, b e * Real.exp ((e - κ) * u) * Real.sin (e * φ) := by
    have := mul_le_mul_of_nonneg_right hmono hsd0
    linarith
  exact mul_comm (Real.exp (κ * u)) _ ▸ mul_le_mul_of_nonneg_left hb hE.le |>.trans_eq' (by ring)

def Mtay (d : ℝ) (S : Finset ℝ) (b : ℝ → ℝ) (R : ℝ) : ℝ :=
  |1 / d| ^ 3 * Real.exp (|1 / d| * R) + ∑ e ∈ S, |b e| * (|e| ^ 3 * Real.exp (|e| * R))

theorem norm_diag (t : ℝ) : ‖(1 - I) * (t : ℂ)‖ ≤ 2 * |t| := by
  calc ‖(1 - I) * (t : ℂ)‖ = ‖(1 : ℂ) - I‖ * |t| := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ (‖(1 : ℂ)‖ + ‖I‖) * |t| := by gcongr; exact norm_sub_le _ _
    _ = 2 * |t| := by rw [norm_one, Complex.norm_I]; ring

theorem ImD_bound (d : ℝ) (S : Finset ℝ) (b : ℝ → ℝ) {a R t : ℝ} (h1 : Dk d S b 1 = 0)
    (h2 : Dk d S b 2 = -a) (ht : |t| ≤ R) :
    a * t ^ 2 - 8 * Mtay d S b (2 * R) * |t| ^ 3 ≤ (Psi d S b ((1 - I) * t)).im := by
  have hT := Psi_taylor2 d S b ((1 - I) * t)
  have hn := norm_diag t
  have hM : |1 / d| ^ 3 * Real.exp (|1 / d| * ‖(1 - I) * (t : ℂ)‖) +
      ∑ e ∈ S, |b e| * (|e| ^ 3 * Real.exp (|e| * ‖(1 - I) * (t : ℂ)‖)) ≤ Mtay d S b (2 * R) := by
    unfold Mtay
    have hn' : ‖(1 - I) * (t : ℂ)‖ ≤ 2 * R := hn.trans (by linarith)
    gcongr with e he
  have hMnn : 0 ≤ Mtay d S b (2 * R) := le_trans (by positivity) hM
  have hpoly : ((Dk d S b 0 : ℂ) + (Dk d S b 1 : ℂ) * ((1 - I) * t) +
      (Dk d S b 2 : ℂ) * ((1 - I) * t) ^ 2 / 2).im = a * t ^ 2 := by
    rw [h1, h2]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.ofReal_zero, zero_mul, add_zero,
      Complex.div_ofNat_im]
    rw [show ((-a : ℝ) : ℂ) * ((1 - I) * t) ^ 2 = ((2 * a * t ^ 2 : ℝ) : ℂ) * I by
      push_cast; ring_nf; rw [Complex.I_sq]; ring]
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have him := Complex.abs_im_le_norm (Psi d S b ((1 - I) * t) -
    ((Dk d S b 0 : ℂ) + (Dk d S b 1 : ℂ) * ((1 - I) * t) + (Dk d S b 2 : ℂ) * ((1 - I) * t) ^ 2 / 2))
  rw [Complex.sub_im, hpoly] at him
  have h3 : ‖(1 - I) * (t : ℂ)‖ ^ 3 ≤ 8 * |t| ^ 3 := by
    calc ‖(1 - I) * (t : ℂ)‖ ^ 3 ≤ (2 * |t|) ^ 3 := by gcongr
      _ = 8 * |t| ^ 3 := by ring
  have h4 : (|1 / d| ^ 3 * Real.exp (|1 / d| * ‖(1 - I) * (t : ℂ)‖) +
      ∑ e ∈ S, |b e| * (|e| ^ 3 * Real.exp (|e| * ‖(1 - I) * (t : ℂ)‖))) *
        ‖(1 - I) * (t : ℂ)‖ ^ 3 ≤ Mtay d S b (2 * R) * (8 * |t| ^ 3) :=
    mul_le_mul hM h3 (by positivity) hMnn
  have := (abs_le.mp him).1
  nlinarith

end Selberg.GapTwo
