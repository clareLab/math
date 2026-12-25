module

public import SelbergOrthogonality.MainFinish.OscError
public import SelbergOrthogonality.Interpolation.LocalErr
public import SelbergOrthogonality.Interpolation.Calculus
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.Analysis.Complex.RealDeriv

@[expose] public section

noncomputable section

open Finset Real

namespace Selberg.MainFinish

open Selberg.Interpolation

def oscE (d β u : ℝ) : ℂ := Complex.exp (((β - π * d * u ^ (2 / d)) : ℝ) * Complex.I)

def oscPh1 (d u : ℝ) : ℝ := -(π * d * (2 / d)) * u ^ (2 / d - 1)

def oscPh2 (d u : ℝ) : ℝ := -(π * d * (2 / d) * (2 / d - 1)) * (u ^ (2 / d - 1) / u)

def oscA (ψ : ℝ → ℝ) (Z u : ℝ) : ℝ := ψ (u / Z)

def oscA1 (ψ : ℝ → ℝ) (Z u : ℝ) : ℝ := deriv ψ (u / Z) / Z

def oscA2 (ψ : ℝ → ℝ) (Z u : ℝ) : ℝ := deriv (deriv ψ) (u / Z) / Z ^ 2

def oscF1 (ψ : ℝ → ℝ) (d β Z u : ℝ) : ℂ :=
  ((oscA1 ψ Z u : ℂ) + (oscA ψ Z u : ℂ) * (oscPh1 d u : ℂ) * Complex.I) * oscE d β u

def oscF2 (ψ : ℝ → ℝ) (d β Z u : ℝ) : ℂ :=
  ((oscA2 ψ Z u : ℂ) + 2 * (oscA1 ψ Z u : ℂ) * (oscPh1 d u : ℂ) * Complex.I +
    (oscA ψ Z u : ℂ) * (oscPh2 d u : ℂ) * Complex.I -
    (oscA ψ Z u : ℂ) * (oscPh1 d u : ℂ) ^ 2) * oscE d β u

theorem signedWindow_eq (ψ : ℝ → ℝ) (d β Z u : ℝ) :
    signedWindow d β ψ Z u = (oscA ψ Z u : ℂ) * oscE d β u := by
  unfold signedWindow oscA oscE
  congr 3
  ring_nf

theorem hasDerivAt_phase {d β u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun u : ℝ => β - π * d * u ^ (2 / d)) (oscPh1 d u) u := by
  have h := ((hasDerivAt_rpow_const (p := 2 / d) (Or.inl hu.ne')).const_mul (π * d)).const_sub β
  refine h.congr_deriv ?_
  unfold oscPh1
  ring

theorem hasDerivAt_oscE {d β u : ℝ} (hu : 0 < u) :
    HasDerivAt (oscE d β) (oscE d β u * ((oscPh1 d u : ℂ) * Complex.I)) u :=
  ((hasDerivAt_phase (β := β) hu).ofReal_comp.mul_const Complex.I).cexp

theorem hasDerivAt_oscPh1 {d u : ℝ} (hu : 0 < u) : HasDerivAt (oscPh1 d) (oscPh2 d u) u := by
  have h := (hasDerivAt_rpow_const (p := 2 / d - 1) (Or.inl hu.ne')).const_mul (-(π * d * (2 / d)))
  refine h.congr_deriv ?_
  unfold oscPh2
  rw [show 2 / d - 1 - 1 = (2 / d - 1) - 1 by ring, rpow_sub_one hu.ne']
  ring

theorem hasDerivAt_oscA {ψ : ℝ → ℝ} (hψ : Differentiable ℝ ψ) (Z u : ℝ) :
    HasDerivAt (oscA ψ Z) (oscA1 ψ Z u) u := by
  have h := (hψ (u / Z)).hasDerivAt.comp u ((hasDerivAt_id u).div_const Z)
  refine h.congr_deriv ?_
  unfold oscA1
  ring

theorem hasDerivAt_oscA1 {ψ : ℝ → ℝ} (hψ : Differentiable ℝ (deriv ψ)) (Z u : ℝ) :
    HasDerivAt (oscA1 ψ Z) (oscA2 ψ Z u) u := by
  have h := ((hψ (u / Z)).hasDerivAt.comp u ((hasDerivAt_id u).div_const Z)).div_const Z
  refine h.congr_deriv ?_
  unfold oscA2
  ring

theorem hasDerivAt_window {ψ : ℝ → ℝ} (hψ : Differentiable ℝ ψ) {d β Z u : ℝ} (hu : 0 < u) :
    HasDerivAt (signedWindow d β ψ Z) (oscF1 ψ d β Z u) u := by
  have hfun : signedWindow d β ψ Z = fun u => (oscA ψ Z u : ℂ) * oscE d β u :=
    funext (signedWindow_eq ψ d β Z)
  rw [hfun]
  refine ((hasDerivAt_oscA hψ Z u).ofReal_comp.mul (hasDerivAt_oscE hu)).congr_deriv ?_
  unfold oscF1
  ring

theorem hasDerivAt_oscF1 {ψ : ℝ → ℝ} (hψ : Differentiable ℝ ψ) (hψ' : Differentiable ℝ (deriv ψ))
    {d β Z u : ℝ} (hu : 0 < u) : HasDerivAt (oscF1 ψ d β Z) (oscF2 ψ d β Z u) u := by
  have h1 := (hasDerivAt_oscA1 hψ' Z u).ofReal_comp
  have h2 := (hasDerivAt_oscA hψ Z u).ofReal_comp
  have h3 := (hasDerivAt_oscPh1 (d := d) hu).ofReal_comp
  have h := ((h1.add ((h2.mul h3).mul_const Complex.I)).mul (hasDerivAt_oscE (d := d) (β := β) hu))
  refine h.congr_deriv ?_
  simp only [Pi.add_apply, Pi.mul_apply]
  unfold oscF2
  linear_combination (oscE d β u * (oscA ψ Z u : ℂ) * (oscPh1 d u : ℂ) ^ 2) * Complex.I_mul_I

theorem deriv_zero_of_not_mem {ψ : ℝ → ℝ} (hsupp : tsupport ψ ⊆ Set.Ioo 1 2) {x : ℝ}
    (hx : x ∉ Set.Ioo (1 : ℝ) 2) : ψ x = 0 ∧ deriv ψ x = 0 ∧ deriv (deriv ψ) x = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · by_contra h
    exact hx (hsupp (subset_tsupport ψ h))
  · by_contra h
    exact hx (hsupp (support_deriv_subset h))
  · by_contra h
    exact hx (hsupp (tsupport_deriv_subset (support_deriv_subset h)))

theorem oscF2_eq_zero {ψ : ℝ → ℝ} (hsupp : tsupport ψ ⊆ Set.Ioo 1 2) (d β : ℝ) {Z u : ℝ}
    (hmem : u / Z ∉ Set.Ioo (1 : ℝ) 2) : oscF2 ψ d β Z u = 0 := by
  obtain ⟨h0, h1, h2⟩ := deriv_zero_of_not_mem hsupp hmem
  simp [oscF2, oscA, oscA1, oscA2, h0, h1, h2]

theorem oscF2_bound {ψ : ℝ → ℝ} (hsupp : tsupport ψ ⊆ Set.Ioo 1 2) {M0 M1 M2 : ℝ}
    (hM0 : ∀ x, |ψ x| ≤ M0) (hM1 : ∀ x, |deriv ψ x| ≤ M1) (hM2 : ∀ x, |deriv (deriv ψ) x| ≤ M2)
    {d β Z u : ℝ} (hd : 2 ≤ d) (hZ : 1 ≤ Z) (hu : 0 < u) :
    ‖oscF2 ψ d β Z u‖ ≤ (M2 + 4 * π * M1 + 2 * π * M0 + 4 * π ^ 2 * M0) * (Z ^ (2 / d - 1)) ^ 2 := by
  have hM0' : 0 ≤ M0 := (abs_nonneg _).trans (hM0 0)
  have hM1' : 0 ≤ M1 := (abs_nonneg _).trans (hM1 0)
  have hM2' : 0 ≤ M2 := (abs_nonneg _).trans (hM2 0)
  have hZ0 : 0 < Z := by linarith
  have hd0 : 0 < d := by linarith
  have hq0 : 0 ≤ 2 / d := by positivity
  have hq1 : 2 / d ≤ 1 := by rw [div_le_one hd0]; exact hd
  have hdq : d * (2 / d) = 2 := by field_simp
  set e1 := Z ^ (2 / d - 1) with he1
  have he1pos : 0 < e1 := rpow_pos_of_pos hZ0 _
  have he1Z : Z⁻¹ ≤ e1 := by
    rw [← rpow_neg_one]
    exact rpow_le_rpow_of_exponent_le hZ (by linarith)
  have hRHS : 0 ≤ (M2 + 4 * π * M1 + 2 * π * M0 + 4 * π ^ 2 * M0) * e1 ^ 2 := by positivity
  by_cases hmem : u / Z ∈ Set.Ioo (1 : ℝ) 2
  · have hZu : Z ≤ u := by
      have := hmem.1
      rw [lt_div_iff₀ hZ0, one_mul] at this
      exact this.le
    have hu1 : u ^ (2 / d - 1) ≤ e1 := rpow_le_rpow_of_nonpos hZ0 hZu (by linarith)
    have hu1' : 0 ≤ u ^ (2 / d - 1) := (rpow_pos_of_pos hu _).le
    have hP1 : |oscPh1 d u| ≤ 2 * π * e1 := by
      unfold oscPh1
      rw [mul_assoc π d, hdq, abs_mul, abs_neg, abs_of_pos (by positivity), abs_of_nonneg hu1']
      have := mul_le_mul_of_nonneg_left hu1 (by positivity : (0 : ℝ) ≤ π * 2)
      linarith
    have hP2 : |oscPh2 d u| ≤ 2 * π * (e1 / Z) := by
      unfold oscPh2
      rw [mul_assoc π d, hdq, abs_mul, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < π * 2),
        abs_of_nonpos (by linarith), abs_of_nonneg (by positivity)]
      have h1 : u ^ (2 / d - 1) / u ≤ e1 / Z :=
        div_le_div₀ he1pos.le hu1 hZ0 hZu
      have h2 : 0 ≤ u ^ (2 / d - 1) / u := by positivity
      calc π * 2 * -(2 / d - 1) * (u ^ (2 / d - 1) / u) ≤ π * 2 * 1 * (e1 / Z) := by
            gcongr
            linarith
        _ = 2 * π * (e1 / Z) := by ring
    have hA : |oscA ψ Z u| ≤ M0 := hM0 _
    have hA1 : |oscA1 ψ Z u| ≤ M1 / Z := by
      unfold oscA1
      rw [abs_div, abs_of_pos hZ0]
      exact div_le_div_of_nonneg_right (hM1 _) hZ0.le
    have hA2 : |oscA2 ψ Z u| ≤ M2 / Z ^ 2 := by
      unfold oscA2
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < Z ^ 2)]
      exact div_le_div_of_nonneg_right (hM2 _) (by positivity)
    have hZe : 1 / Z ≤ e1 := by rw [one_div]; exact he1Z
    have hZe2 : 1 / Z ^ 2 ≤ e1 ^ 2 := by
      rw [one_div, ← inv_pow]
      exact pow_le_pow_left₀ (by positivity) he1Z 2
    have hZe3 : e1 / Z ≤ e1 ^ 2 := by
      rw [div_eq_mul_one_div, sq]
      exact mul_le_mul_of_nonneg_left hZe he1pos.le
    have n1 : ‖(oscA2 ψ Z u : ℂ)‖ ≤ M2 * e1 ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      calc |oscA2 ψ Z u| ≤ M2 / Z ^ 2 := hA2
        _ = M2 * (1 / Z ^ 2) := by ring
        _ ≤ M2 * e1 ^ 2 := mul_le_mul_of_nonneg_left hZe2 hM2'
    have n2 : ‖2 * (oscA1 ψ Z u : ℂ) * (oscPh1 d u : ℂ) * Complex.I‖ ≤ 4 * π * M1 * e1 ^ 2 := by
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
        Complex.norm_ofNat]
      calc 2 * |oscA1 ψ Z u| * |oscPh1 d u| ≤ 2 * (M1 / Z) * (2 * π * e1) := by
            gcongr
        _ = 4 * π * M1 * (e1 / Z) := by ring
        _ ≤ 4 * π * M1 * e1 ^ 2 := mul_le_mul_of_nonneg_left hZe3 (by positivity)
    have n3 : ‖(oscA ψ Z u : ℂ) * (oscPh2 d u : ℂ) * Complex.I‖ ≤ 2 * π * M0 * e1 ^ 2 := by
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
      calc |oscA ψ Z u| * |oscPh2 d u| ≤ M0 * (2 * π * (e1 / Z)) := by
            gcongr
        _ = 2 * π * M0 * (e1 / Z) := by ring
        _ ≤ 2 * π * M0 * e1 ^ 2 := mul_le_mul_of_nonneg_left hZe3 (by positivity)
    have n4 : ‖(oscA ψ Z u : ℂ) * (oscPh1 d u : ℂ) ^ 2‖ ≤ 4 * π ^ 2 * M0 * e1 ^ 2 := by
      simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      calc |oscA ψ Z u| * |oscPh1 d u| ^ 2 ≤ M0 * (2 * π * e1) ^ 2 := by
            gcongr
        _ = 4 * π ^ 2 * M0 * e1 ^ 2 := by ring
    calc ‖oscF2 ψ d β Z u‖ = ‖(oscA2 ψ Z u : ℂ) + 2 * (oscA1 ψ Z u : ℂ) * (oscPh1 d u : ℂ) *
          Complex.I + (oscA ψ Z u : ℂ) * (oscPh2 d u : ℂ) * Complex.I -
          (oscA ψ Z u : ℂ) * (oscPh1 d u : ℂ) ^ 2‖ := by
          rw [oscF2, norm_mul, oscE, Complex.norm_exp_ofReal_mul_I, mul_one]
      _ ≤ ‖(oscA2 ψ Z u : ℂ)‖ + ‖2 * (oscA1 ψ Z u : ℂ) * (oscPh1 d u : ℂ) * Complex.I‖ +
          ‖(oscA ψ Z u : ℂ) * (oscPh2 d u : ℂ) * Complex.I‖ +
          ‖(oscA ψ Z u : ℂ) * (oscPh1 d u : ℂ) ^ 2‖ :=
        (norm_sub_le _ _).trans (add_le_add_left norm_add₃_le _)
      _ ≤ M2 * e1 ^ 2 + 4 * π * M1 * e1 ^ 2 + 2 * π * M0 * e1 ^ 2 + 4 * π ^ 2 * M0 * e1 ^ 2 := by
        gcongr
      _ = (M2 + 4 * π * M1 + 2 * π * M0 + 4 * π ^ 2 * M0) * e1 ^ 2 := by ring
  · rw [oscF2_eq_zero hsupp d β hmem, norm_zero]
    exact hRHS

def oscK (M0 M1 M2 : ℝ) : ℝ := M2 + 4 * π * M1 + 2 * π * M0 + 4 * π ^ 2 * M0

theorem S_finite {A : ℕ → ℂ} {ψ : ℝ → ℝ} (hsupp : tsupport ψ ⊆ Set.Ioo 1 2) {d β Z X : ℝ}
    (hZ : 0 < Z) (hX : 0 < X) {N : ℕ} (hN : 2 * Z / X < N) {t : ℝ} (ht : X ≤ t) :
    ∑' m : ℕ, A m * signedWindow d β ψ Z (m * t) =
      ∑ m ∈ Ico 1 N, A m * signedWindow d β ψ Z (m * t) := by
  have hsupp' : Function.support ψ ⊆ Set.Ioo (1 : ℝ) 2 := (subset_tsupport ψ).trans hsupp
  refine tsum_eq_sum fun m hm => ?_
  rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hm
  rw [window_eq_zero hsupp', mul_zero]
  intro h
  rcases hm with hm | hm
  · have : m = 0 := by omega
    subst this
    norm_num at h
  · have hm' : (N : ℝ) ≤ m := by exact_mod_cast hm
    have h2 := h.2
    rw [div_lt_iff₀ hZ] at h2
    rw [div_lt_iff₀ hX] at hN
    have : (N : ℝ) * X ≤ m * t := by
      apply mul_le_mul hm' ht hX.le
      positivity
    linarith

theorem S_secant_bound {A : ℕ → ℂ} {CA ε : ℝ} (hA : ∀ m : ℕ, 1 ≤ m → ‖A m‖ ≤ CA * (m : ℝ) ^ ε)
    (hε : 0 ≤ ε) {ψ : ℝ → ℝ} (hsupp : tsupport ψ ⊆ Set.Ioo 1 2) (hψ : Differentiable ℝ ψ)
    (hψ' : Differentiable ℝ (deriv ψ)) {M0 M1 M2 : ℝ}
    (hM0 : ∀ x, |ψ x| ≤ M0) (hM1 : ∀ x, |deriv ψ x| ≤ M1) (hM2 : ∀ x, |deriv (deriv ψ) x| ≤ M2)
    {d β Z X H x : ℝ} (hd : 2 ≤ d) (hZ : 1 ≤ Z) (hX : 0 < X) (hH : 0 < H)
    (hx : x ∈ Set.Icc X (X + H)) :
    ‖(∑' m : ℕ, A m * signedWindow d β ψ Z (m * x)) -
        (∑' m : ℕ, A m * signedWindow d β ψ Z (m * X)) -
        ((x - X) / H : ℝ) • ((∑' m : ℕ, A m * signedWindow d β ψ Z (m * (X + H))) -
          (∑' m : ℕ, A m * signedWindow d β ψ Z (m * X)))‖ ≤
      CA * oscK M0 M1 M2 * (Z ^ (2 / d - 1)) ^ 2 * (2 * Z / X) ^ 3 * (2 * Z / X) ^ ε * H ^ 2 := by
  have hZ0 : 0 < Z := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * Z / X)
  set w := signedWindow d β ψ Z
  set g : ℝ → ℂ := fun t => ∑ m ∈ Ico 1 N, A m * w (m * t) with hg
  set g₁ : ℝ → ℂ := fun t => ∑ m ∈ Ico 1 N, A m * ((m : ℂ) * oscF1 ψ d β Z (m * t)) with hg₁
  set g₂ : ℝ → ℂ := fun t => ∑ m ∈ Ico 1 N, A m * ((m : ℂ) ^ 2 * oscF2 ψ d β Z (m * t)) with hg₂
  have hfin : ∀ t, X ≤ t → ∑' m : ℕ, A m * w (m * t) = g t := fun t ht =>
    S_finite hsupp hZ0 hX hN ht
  have hpos : ∀ t ∈ Set.Icc X (X + H), ∀ m ∈ Ico 1 N, 0 < (m : ℝ) * t := by
    intro t ht m hm
    have : (1 : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Ico.mp hm).1
    have := lt_of_lt_of_le hX ht.1
    positivity
  have hd1 : ∀ t ∈ Set.Icc X (X + H), HasDerivAt g (g₁ t) t := by
    intro t ht
    have h := HasDerivAt.fun_sum (u := Ico 1 N) (x := t)
      (A := fun m t => A m * w (m * t))
      (A' := fun m => A m * ((m : ℂ) * oscF1 ψ d β Z (m * t))) fun m hm => by
        have h1 := (hasDerivAt_window (d := d) (β := β) (Z := Z) hψ (hpos t ht m hm)).scomp t
          ((hasDerivAt_id t).const_mul (m : ℝ))
        have h2 := h1.const_mul (A m)
        refine h2.congr_deriv ?_
        rw [mul_one, Complex.real_smul]
        push_cast
        ring
    exact h
  have hd2 : ∀ t ∈ Set.Icc X (X + H), HasDerivAt g₁ (g₂ t) t := by
    intro t ht
    have h := HasDerivAt.fun_sum (u := Ico 1 N) (x := t)
      (A := fun m t => A m * ((m : ℂ) * oscF1 ψ d β Z (m * t)))
      (A' := fun m => A m * ((m : ℂ) ^ 2 * oscF2 ψ d β Z (m * t))) fun m hm => by
        have h1 := (hasDerivAt_oscF1 (d := d) (β := β) (Z := Z) hψ hψ' (hpos t ht m hm)).scomp t
          ((hasDerivAt_id t).const_mul (m : ℝ))
        have h2 := (h1.const_mul (m : ℂ)).const_mul (A m)
        refine h2.congr_deriv ?_
        rw [mul_one, Complex.real_smul]
        push_cast
        ring
    exact h
  set Q := 2 * Z / X with hQ
  have hQ0 : 0 < Q := by positivity
  set e1 := Z ^ (2 / d - 1)
  set B := CA * (Q ^ ε * Q ^ 2) * (oscK M0 M1 M2 * e1 ^ 2) with hB
  have hCA : 0 ≤ CA := by
    have h := (norm_nonneg _).trans (hA 1 le_rfl)
    simpa using h
  have hK : 0 ≤ oscK M0 M1 M2 := by
    have hM0' : 0 ≤ M0 := (abs_nonneg _).trans (hM0 0)
    have hM1' : 0 ≤ M1 := (abs_nonneg _).trans (hM1 0)
    have hM2' : 0 ≤ M2 := (abs_nonneg _).trans (hM2 0)
    unfold oscK
    positivity
  have hB0 : 0 ≤ B := by positivity
  have hterm : ∀ t ∈ Set.Icc X (X + H), ∀ m ∈ Ico 1 N,
      ‖A m * ((m : ℂ) ^ 2 * oscF2 ψ d β Z (m * t))‖ ≤ if (m : ℝ) ≤ Q then B else 0 := by
    intro t ht m hm
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Ico.mp hm).1
    have ht0 : 0 < t := lt_of_lt_of_le hX ht.1
    split_ifs with hmQ
    · rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
      have h1 : ‖A m‖ ≤ CA * Q ^ ε :=
        (hA m (by exact_mod_cast hm1)).trans
          (mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) hmQ hε) hCA)
      have h2 : (m : ℝ) ^ 2 ≤ Q ^ 2 := pow_le_pow_left₀ (by positivity) hmQ 2
      have h3 := oscF2_bound (β := β) hsupp hM0 hM1 hM2 hd hZ (hpos t ht m hm)
      calc ‖A m‖ * ((m : ℝ) ^ 2 * ‖oscF2 ψ d β Z (m * t)‖)
          ≤ (CA * Q ^ ε) * (Q ^ 2 * (oscK M0 M1 M2 * e1 ^ 2)) := by
            gcongr
            exact h3
        _ = B := by rw [hB]; ring
    · rw [oscF2_eq_zero hsupp d β, mul_zero, mul_zero, norm_zero]
      intro hmem
      apply hmQ
      have h2 := hmem.2
      rw [div_lt_iff₀ hZ0] at h2
      rw [hQ, le_div_iff₀ hX]
      have : (m : ℝ) * X ≤ m * t := mul_le_mul_of_nonneg_left ht.1 (by positivity)
      linarith
  have hcard : (((Ico 1 N).filter fun m : ℕ => (m : ℝ) ≤ Q).card : ℝ) ≤ Q := by
    have hsub : (Ico 1 N).filter (fun m : ℕ => (m : ℝ) ≤ Q) ⊆ Icc 1 ⌊Q⌋₊ := by
      intro m hm
      rw [Finset.mem_filter, Finset.mem_Ico] at hm
      rw [Finset.mem_Icc]
      exact ⟨hm.1.1, Nat.le_floor hm.2⟩
    have := Finset.card_le_card hsub
    rw [Nat.card_Icc, Nat.add_sub_cancel] at this
    calc (((Ico 1 N).filter fun m : ℕ => (m : ℝ) ≤ Q).card : ℝ) ≤ ⌊Q⌋₊ := by exact_mod_cast this
      _ ≤ Q := Nat.floor_le hQ0.le
  have hS : ∀ t ∈ Set.Icc X (X + H), ‖g₂ t‖ ≤ Q * B := by
    intro t ht
    calc ‖g₂ t‖ ≤ ∑ m ∈ Ico 1 N, ‖A m * ((m : ℂ) ^ 2 * oscF2 ψ d β Z (m * t))‖ := norm_sum_le _ _
      _ ≤ ∑ m ∈ Ico 1 N, if (m : ℝ) ≤ Q then B else 0 := Finset.sum_le_sum (hterm t ht)
      _ = ((Ico 1 N).filter fun m : ℕ => (m : ℝ) ≤ Q).card * B := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      _ ≤ Q * B := mul_le_mul_of_nonneg_right hcard hB0
  have hsec := secant_quad hH hx hd1 hd2 hS
  rw [hfin x hx.1, hfin X le_rfl, hfin (X + H) (by linarith)]
  refine hsec.trans (le_of_eq ?_)
  rw [hB]
  ring

theorem S_localErr_large {A : ℕ → ℂ} {CA ε : ℝ} (hA : ∀ m : ℕ, 1 ≤ m → ‖A m‖ ≤ CA * (m : ℝ) ^ ε)
    (hε : 0 ≤ ε) {ψ : ℝ → ℝ} (hsupp : tsupport ψ ⊆ Set.Ioo 1 2) (hψ : Differentiable ℝ ψ)
    (hψ' : Differentiable ℝ (deriv ψ)) {M0 M1 M2 : ℝ}
    (hM0 : ∀ x, |ψ x| ≤ M0) (hM1 : ∀ x, |deriv ψ x| ≤ M1) (hM2 : ∀ x, |deriv (deriv ψ) x| ≤ M2)
    {d β Z X H x : ℝ} (hd : 2 ≤ d) (hZ : 1 ≤ Z) (hX : 1 < X) (hH : 0 < H)
    (hdet : IsUnit (gram 2 X H).det) (hinv : ∀ r r', |(gram 2 X H)⁻¹ r r'| ≤ gramK)
    (hcard : ((primesIn X H).card : ℝ) ≤ 17 * H / Real.log X) (h₀ : X ≤ x) (h₁ : x < X + H) :
    ‖(∑' m : ℕ, A m * signedWindow d β ψ Z (m * x)) -
        recover 2 X H (Interpolation.moment 2 X H
          (fun p : ℕ => ∑' m : ℕ, A m * signedWindow d β ψ Z ((m : ℝ) * (p : ℝ)))) x‖ ≤
      (1 + 68 * gramK) *
        (CA * oscK M0 M1 M2 * (Z ^ (2 / d - 1)) ^ 2 * (2 * Z / X) ^ 3 * (2 * Z / X) ^ ε * H ^ 2) := by
  have hX0 : 0 < X := by linarith
  have hCA : 0 ≤ CA := by
    have h := (norm_nonneg _).trans (hA 1 le_rfl)
    simpa using h
  have hK : 0 ≤ oscK M0 M1 M2 := by
    have hM0' : 0 ≤ M0 := (abs_nonneg _).trans (hM0 0)
    have hM1' : 0 ≤ M1 := (abs_nonneg _).trans (hM1 0)
    have hM2' : 0 ≤ M2 := (abs_nonneg _).trans (hM2 0)
    unfold oscK
    positivity
  refine local_err_bound
    (G := CA * oscK M0 M1 M2 * (Z ^ (2 / d - 1)) ^ 2 * (2 * Z / X) ^ 3 * (2 * Z / X) ^ ε * H ^ 2)
    hX hH (by positivity) hdet hinv hcard
    (fun t : ℝ => ∑' m : ℕ, A m * signedWindow d β ψ Z ((m : ℝ) * t)) (fun y hy₀ hy₁ => ?_) h₀ h₁
  have h := S_secant_bound (β := β) hA hε hsupp hψ hψ' hM0 hM1 hM2 hd hZ hX0 hH ⟨hy₀, hy₁.le⟩
  unfold secant
  rw [sub_add_eq_sub_sub]
  exact h

end Selberg.MainFinish
