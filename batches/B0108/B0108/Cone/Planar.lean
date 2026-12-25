module

public import B0108.Cone.SineComparison
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

@[expose] public section

open Real

namespace B0108

noncomputable section

def cosineDist (r r' ψ : ℝ) : ℝ := √(r ^ 2 + r' ^ 2 - 2 * r * r' * cos ψ)

theorem sq_add_sq_sub_mul_cos_nonneg (r r' ψ : ℝ) : 0 ≤ r ^ 2 + r' ^ 2 - 2 * r * r' * cos ψ := by
  nlinarith [mul_nonneg (by linarith [neg_one_le_cos ψ] : (0 : ℝ) ≤ 1 + cos ψ)
    (sq_nonneg (r - r')), mul_nonneg (by linarith [cos_le_one ψ] : (0 : ℝ) ≤ 1 - cos ψ)
    (sq_nonneg (r + r'))]

theorem cosineDist_nonneg (r r' ψ : ℝ) : 0 ≤ cosineDist r r' ψ := Real.sqrt_nonneg _

theorem cosineDist_sq (r r' ψ : ℝ) :
    cosineDist r r' ψ ^ 2 = r ^ 2 + r' ^ 2 - 2 * r * r' * cos ψ :=
  Real.sq_sqrt (sq_add_sq_sub_mul_cos_nonneg r r' ψ)

theorem cosineDist_eq_of_sq {r r' ψ c : ℝ} (hc : 0 ≤ c)
    (h : r ^ 2 + r' ^ 2 - 2 * r * r' * cos ψ = c ^ 2) : cosineDist r r' ψ = c := by
  rw [cosineDist, h, Real.sqrt_sq hc]

theorem cosineDist_le_of_sq {r r' ψ c : ℝ} (hc : 0 ≤ c)
    (h : r ^ 2 + r' ^ 2 - 2 * r * r' * cos ψ ≤ c ^ 2) : cosineDist r r' ψ ≤ c :=
  (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq hc)

theorem le_cosineDist_of_sq {r r' ψ c : ℝ} (hc : 0 ≤ c)
    (h : c ^ 2 ≤ r ^ 2 + r' ^ 2 - 2 * r * r' * cos ψ) : c ≤ cosineDist r r' ψ :=
  (Real.sqrt_sq hc).symm.trans_le (Real.sqrt_le_sqrt h)

theorem cosineDist_comm (r r' ψ : ℝ) : cosineDist r r' ψ = cosineDist r' r ψ := by
  unfold cosineDist
  ring_nf

theorem cosineDist_zero_left (ψ : ℝ) {r : ℝ} (hr : 0 ≤ r) : cosineDist 0 r ψ = r :=
  cosineDist_eq_of_sq hr (by ring)

theorem cosineDist_zero_right (ψ : ℝ) {r : ℝ} (hr : 0 ≤ r) : cosineDist r 0 ψ = r :=
  cosineDist_eq_of_sq hr (by ring)

theorem cosineDist_self_zero (r : ℝ) : cosineDist r r 0 = 0 :=
  cosineDist_eq_of_sq le_rfl (by rw [cos_zero]; ring)

theorem cosineDist_le_add {r r' : ℝ} (hr : 0 ≤ r) (hr' : 0 ≤ r') (ψ : ℝ) :
    cosineDist r r' ψ ≤ r + r' :=
  cosineDist_le_of_sq (by linarith) (by
    nlinarith [mul_nonneg (mul_nonneg hr hr') (by linarith [neg_one_le_cos ψ] :
      (0 : ℝ) ≤ 1 + cos ψ)])

theorem cosineDist_pi {r r' : ℝ} (hr : 0 ≤ r) (hr' : 0 ≤ r') : cosineDist r r' π = r + r' :=
  cosineDist_eq_of_sq (by linarith) (by rw [cos_pi]; ring)

theorem abs_sub_le_cosineDist {r r' : ℝ} (hr : 0 ≤ r) (hr' : 0 ≤ r') (ψ : ℝ) :
    |r - r'| ≤ cosineDist r r' ψ :=
  le_cosineDist_of_sq (abs_nonneg _) (by
    rw [sq_abs]
    nlinarith [mul_nonneg (mul_nonneg hr hr') (by linarith [cos_le_one ψ] :
      (0 : ℝ) ≤ 1 - cos ψ)])

theorem cosineDist_le_cosineDist {r r' ψ ψ' : ℝ} (hr : 0 ≤ r) (hr' : 0 ≤ r') (hψ : 0 ≤ ψ)
    (hψψ' : ψ ≤ ψ') (hψ' : ψ' ≤ π) : cosineDist r r' ψ ≤ cosineDist r r' ψ' := by
  have h := cos_le_cos_of_nonneg_of_le_pi hψ hψ' hψψ'
  exact Real.sqrt_le_sqrt (by nlinarith [mul_nonneg hr hr'])

def planePoint (r ψ : ℝ) : ℂ := ⟨r * cos ψ, r * sin ψ⟩

theorem dist_planePoint (r r' ψ ψ' : ℝ) :
    dist (planePoint r ψ) (planePoint r' ψ') = cosineDist r r' (ψ - ψ') := by
  refine (cosineDist_eq_of_sq dist_nonneg ?_).symm
  rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    cos_sub]
  show _ = (r * cos ψ - r' * cos ψ') * (r * cos ψ - r' * cos ψ') +
    (r * sin ψ - r' * sin ψ') * (r * sin ψ - r' * sin ψ')
  linear_combination (-r ^ 2) * sin_sq_add_cos_sq ψ + (-r' ^ 2) * sin_sq_add_cos_sq ψ'

theorem cosineDist_triangle {r₁ r₂ r₃ a b c : ℝ} (h₁ : 0 ≤ r₁) (h₂ : 0 ≤ r₂) (h₃ : 0 ≤ r₃)
    (_ha : 0 ≤ a) (haπ : a ≤ π) (_hb : 0 ≤ b) (hbπ : b ≤ π) (hc : 0 ≤ c) (hcπ : c ≤ π)
    (hcab : c ≤ a + b) : cosineDist r₁ r₃ c ≤ cosineDist r₁ r₂ a + cosineDist r₂ r₃ b := by
  rcases le_or_gt (a + b) π with hab | hab
  · have e₁ := dist_planePoint r₁ r₂ (a + b) b
    have e₂ := dist_planePoint r₂ r₃ b 0
    have e₃ := dist_planePoint r₁ r₃ (a + b) 0
    rw [add_sub_cancel_right] at e₁
    rw [sub_zero] at e₂ e₃
    calc cosineDist r₁ r₃ c ≤ cosineDist r₁ r₃ (a + b) :=
          cosineDist_le_cosineDist h₁ h₃ hc hcab hab
      _ ≤ cosineDist r₁ r₂ a + cosineDist r₂ r₃ b := by
          rw [← e₁, ← e₂, ← e₃]
          exact dist_triangle _ _ _
  · have e₁ := dist_planePoint r₁ r₂ π (π - a)
    have e₂ := dist_planePoint r₂ r₃ (π - a) 0
    have e₃ := dist_planePoint r₁ r₃ π 0
    rw [sub_sub_cancel] at e₁
    rw [sub_zero] at e₂ e₃
    calc cosineDist r₁ r₃ c ≤ cosineDist r₁ r₃ π :=
          cosineDist_le_cosineDist h₁ h₃ hc hcπ le_rfl
      _ ≤ cosineDist r₁ r₂ a + cosineDist r₂ r₃ (π - a) := by
          rw [← e₁, ← e₂, ← e₃]
          exact dist_triangle _ _ _
      _ ≤ cosineDist r₁ r₂ a + cosineDist r₂ r₃ b :=
          add_le_add le_rfl (cosineDist_le_cosineDist (ψ := π - a) (ψ' := b) h₂ h₃
            (by linarith) (by linarith) hbπ)

theorem sq_cosineDist_le {r r' : ℝ} (hr : 0 ≤ r) (hr' : 0 ≤ r') (ψ : ℝ) :
    cosineDist r r' ψ ^ 2 ≤ (r - r') ^ 2 + r * r' * ψ ^ 2 := by
  rw [cosineDist_sq]
  have h : 1 - ψ ^ 2 / 2 ≤ cos ψ := one_sub_sq_div_two_le_cos
  nlinarith [mul_nonneg hr hr']

theorem mul_sq_le_sq_cosineDist {r r' ψ : ℝ} (hr : 0 ≤ r) (hr' : 0 ≤ r') (hψ : 0 ≤ ψ)
    (hψπ : ψ ≤ π) : 4 * r * r' * ψ ^ 2 ≤ π ^ 2 * cosineDist r r' ψ ^ 2 := by
  rw [cosineDist_sq]
  have e : cos ψ = 1 - 2 * sin (ψ / 2) ^ 2 := by
    have h := cos_two_mul (ψ / 2)
    rw [show 2 * (ψ / 2) = ψ by ring] at h
    nlinarith [sin_sq_add_cos_sq (ψ / 2)]
  have hs : 2 / π * (ψ / 2) ≤ sin (ψ / 2) := mul_le_sin (by linarith) (by linarith)
  rw [show 2 / π * (ψ / 2) = ψ / π by ring, div_le_iff₀ pi_pos] at hs
  have hs' : ψ ≤ π * sin (ψ / 2) := by linarith
  have h2 : ψ ^ 2 ≤ (π * sin (ψ / 2)) ^ 2 := pow_le_pow_left₀ hψ hs' 2
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 4 * r * r'),
    mul_nonneg (sq_nonneg π) (sq_nonneg (r - r'))]

theorem eq_of_cosineDist_eq_zero {r r' ψ : ℝ} (hr : 0 < r) (hr' : 0 ≤ r') (hψ : 0 ≤ ψ)
    (hψπ : ψ ≤ π) (h : cosineDist r r' ψ = 0) : r = r' ∧ ψ = 0 := by
  have h1 := abs_sub_le_cosineDist hr.le hr' ψ
  rw [h] at h1
  have hrr : r = r' := sub_eq_zero.1 (abs_nonpos_iff.1 h1)
  refine ⟨hrr, ?_⟩
  have h2 := mul_sq_le_sq_cosineDist hr.le hr' hψ hψπ
  rw [h, ← hrr] at h2
  have h3 : ψ ^ 2 ≤ 0 := by nlinarith [mul_pos hr hr]
  exact pow_eq_zero_iff (n := 2) two_ne_zero |>.1 (le_antisymm h3 (sq_nonneg ψ))

end

end B0108
