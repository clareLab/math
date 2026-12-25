module

public import SelbergOrthogonality.Interpolation.Kappa
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

noncomputable section

open Real Set MeasureTheory

namespace Selberg.Interpolation

structure KernelFamily where
  ϖ : ℝ
  K : ℕ → ℝ → ℂ
  K₁ : ℕ → ℝ → ℂ
  K₂ : ℕ → ℝ → ℂ
  T : ℕ → ℝ
  B : ℕ → ℝ
  c : ℕ → ℝ
  dK : ∀ k v, 0 < v → HasDerivAt (K k) (K₁ k v / v) v
  dK₁ : ∀ k v, 0 < v → HasDerivAt (K₁ k) (K₂ k v / v) v

namespace KernelFamily

variable (F : KernelFamily)

def sec1 (k : ℕ) (X _H y x m : ℝ) : ℂ :=
  F.K k (m * y * x) - F.K k (m * y * X) - (x - X) • (F.K₁ k (m * y * X) / X)

def del2 (k : ℕ) (Bs y m : ℝ) : ℂ :=
  (∫ z in Icc (0 : ℝ) 1, (kap z : ℂ) * F.K k (y * (m + Bs * z))) - F.K k (y * m)

variable {F}

theorem hasDerivAt_mul {k : ℕ} {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    HasDerivAt (fun t => F.K k (c * t)) (F.K₁ k (c * t) / t) t := by
  have hl : HasDerivAt (fun t : ℝ => c * t) c t := by simpa using (hasDerivAt_id t).const_mul c
  have h := (F.dK k (c * t) (mul_pos hc ht)).scomp t hl
  refine h.congr_deriv ?_
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  rw [Complex.real_smul]
  push_cast
  field_simp

theorem hasDerivAt_mul₁ {k : ℕ} {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    HasDerivAt (fun t => F.K₁ k (c * t) / t) ((F.K₂ k (c * t) - F.K₁ k (c * t)) / (t : ℂ) ^ 2) t := by
  have h1 : HasDerivAt (fun t => F.K₁ k (c * t)) (F.K₂ k (c * t) / t) t := by
    have hl : HasDerivAt (fun t : ℝ => c * t) c t := by simpa using (hasDerivAt_id t).const_mul c
    have h := (F.dK₁ k (c * t) (mul_pos hc ht)).scomp t hl
    refine h.congr_deriv ?_
    have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    rw [Complex.real_smul]
    push_cast
    field_simp
  have h2 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  convert h1.div h2 ht' using 1
  field_simp

theorem hasDerivAt_exp {k : ℕ} {c s : ℝ} (hc : 0 < c) :
    HasDerivAt (fun s => F.K k (c * exp s)) (F.K₁ k (c * exp s)) s := by
  have h := (F.dK k (c * exp s) (mul_pos hc (exp_pos s))).scomp s ((Real.hasDerivAt_exp s).const_mul c)
  refine h.congr_deriv ?_
  rw [Complex.real_smul]
  have : ((c * exp s : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (mul_pos hc (exp_pos s)).ne'
  field_simp

theorem sec1_le {k : ℕ} {X H y x m G : ℝ} (hX : 0 < X) (hH : 0 < H) (hc : 0 < m * y)
    (hx : x ∈ Icc X (X + H)) (hT : 1 ≤ F.T k)
    (hG : ∀ t ∈ Icc X (X + H), ‖F.K₁ k (m * y * t)‖ ≤ G * F.T k ∧ ‖F.K₂ k (m * y * t)‖ ≤ G * F.T k ^ 2) :
    ‖F.sec1 k X H y x m‖ ≤ 2 * G * min ((H / X * F.T k) ^ 2) (H / X * F.T k) := by
  have hT0 : 0 < F.T k := by linarith
  have hG0 : 0 ≤ G := by
    have := (hG X ⟨le_rfl, by linarith⟩).1
    have h0 := (norm_nonneg _).trans this
    exact nonneg_of_mul_nonneg_left h0 hT0
  have hpos : ∀ t ∈ Icc X (X + H), 0 < t := fun t ht => hX.trans_le ht.1
  have hd : ∀ t ∈ Icc X (X + H), HasDerivAt (fun t => F.K k (m * y * t)) (F.K₁ k (m * y * t) / t) t :=
    fun t ht => hasDerivAt_mul hc (hpos t ht)
  have hd₁ : ∀ t ∈ Icc X (X + H), HasDerivAt (fun t => F.K₁ k (m * y * t) / t)
      ((F.K₂ k (m * y * t) - F.K₁ k (m * y * t)) / (t : ℂ) ^ 2) t :=
    fun t ht => hasDerivAt_mul₁ hc (hpos t ht)
  have hb1 : ∀ t ∈ Icc X (X + H), ‖F.K₁ k (m * y * t) / (t : ℂ)‖ ≤ G * F.T k / X := by
    intro t ht
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hpos t ht).le]
    calc ‖F.K₁ k (m * y * t)‖ / t ≤ G * F.T k / t := div_le_div_of_nonneg_right (hG t ht).1 (hpos t ht).le
      _ ≤ G * F.T k / X := div_le_div_of_nonneg_left (by positivity) hX ht.1
  have hb2 : ∀ t ∈ Icc X (X + H), ‖(F.K₂ k (m * y * t) - F.K₁ k (m * y * t)) / (t : ℂ) ^ 2‖ ≤
      2 * G * F.T k ^ 2 / X ^ 2 := by
    intro t ht
    have ht0 := hpos t ht
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0.le]
    have h1 : ‖F.K₂ k (m * y * t) - F.K₁ k (m * y * t)‖ ≤ 2 * G * F.T k ^ 2 := by
      refine (norm_sub_le _ _).trans ?_
      have := (hG t ht).1
      have := (hG t ht).2
      have : G * F.T k ≤ G * F.T k ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hG0
      linarith
    calc ‖F.K₂ k (m * y * t) - F.K₁ k (m * y * t)‖ / t ^ 2 ≤ 2 * G * F.T k ^ 2 / t ^ 2 :=
          div_le_div_of_nonneg_right h1 (by positivity)
      _ ≤ 2 * G * F.T k ^ 2 / X ^ 2 := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        exact pow_le_pow_left₀ hX.le ht.1 2
  have q := taylor_le hx.1 (fun t ht => hd t ⟨ht.1, ht.2.trans hx.2⟩)
    (fun t ht => hd₁ t ⟨ht.1, ht.2.trans hx.2⟩) (fun t ht => hb2 t ⟨ht.1, ht.2.trans hx.2⟩)
  have l := mvt_le hx.1 (fun t ht => hd t ⟨ht.1, ht.2.trans hx.2⟩)
    (fun t ht => hb1 t ⟨ht.1, ht.2.trans hx.2⟩)
  have hh : 0 ≤ x - X := sub_nonneg.mpr hx.1
  have hle : x - X ≤ H := by linarith [hx.2]
  unfold sec1
  rw [mul_min_of_nonneg _ _ (by positivity)]
  refine le_min ?_ ?_
  · refine q.trans ?_
    calc 2 * G * F.T k ^ 2 / X ^ 2 * (x - X) ^ 2 ≤
        2 * G * F.T k ^ 2 / X ^ 2 * H ^ 2 := by gcongr
      _ = _ := by field_simp
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hh]
    calc ‖F.K k (m * y * x) - F.K k (m * y * X)‖ + (x - X) * ‖F.K₁ k (m * y * X) / (X : ℂ)‖
        ≤ G * F.T k / X * (x - X) + (x - X) * (G * F.T k / X) :=
          add_le_add l (mul_le_mul_of_nonneg_left (hb1 X ⟨le_rfl, by linarith⟩) hh)
      _ ≤ G * F.T k / X * H + H * (G * F.T k / X) := by gcongr
      _ = _ := by field_simp; ring

theorem sec1_shift_x {k : ℕ} {X H y x x' m G : ℝ} (hX : 0 < X) (hH : 0 < H) (hc : 0 < m * y)
    (hx : x ∈ Icc X (X + H)) (hx' : x' ∈ Icc X (X + H)) (_hT : 1 ≤ F.T k)
    (hG : ∀ t ∈ Icc X (X + H), ‖F.K₁ k (m * y * t)‖ ≤ G * F.T k) :
    ‖F.sec1 k X H y x m - F.sec1 k X H y x' m‖ ≤ 2 * (G * F.T k / X) * |x - x'| := by
  have hpos : ∀ t ∈ Icc X (X + H), 0 < t := fun t ht => hX.trans_le ht.1
  have hd : ∀ t ∈ Icc X (X + H), HasDerivAt (fun t => F.K k (m * y * t)) (F.K₁ k (m * y * t) / t) t :=
    fun t ht => hasDerivAt_mul hc (hpos t ht)
  have hb1 : ∀ t ∈ Icc X (X + H), ‖F.K₁ k (m * y * t) / (t : ℂ)‖ ≤ G * F.T k / X := by
    intro t ht
    have hG0 : 0 ≤ G * F.T k := (norm_nonneg _).trans (hG t ht)
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hpos t ht).le]
    calc ‖F.K₁ k (m * y * t)‖ / t ≤ G * F.T k / t := div_le_div_of_nonneg_right (hG t ht) (hpos t ht).le
      _ ≤ G * F.T k / X := div_le_div_of_nonneg_left hG0 hX ht.1
  have hS0 : 0 ≤ G * F.T k / X := (norm_nonneg _).trans (hb1 X ⟨le_rfl, by linarith⟩)
  have e1 := mvt_le' (a := x') (b := x) (fun t ht => hd t (uIcc_subset_Icc hx' hx ht))
    (fun t ht => hb1 t (uIcc_subset_Icc hx' hx ht))
  have key : F.sec1 k X H y x m - F.sec1 k X H y x' m =
      (F.K k (m * y * x) - F.K k (m * y * x')) -
        (x - x') • (F.K₁ k (m * y * X) / (X : ℂ)) := by
    simp only [sec1, sub_smul]
    abel
  rw [key]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs]
  calc ‖F.K k (m * y * x) - F.K k (m * y * x')‖ +
      |x - x'| * ‖F.K₁ k (m * y * X) / (X : ℂ)‖
      ≤ G * F.T k / X * |x - x'| + |x - x'| * (G * F.T k / X) :=
        add_le_add e1 (mul_le_mul_of_nonneg_left (hb1 X ⟨le_rfl, by linarith⟩) (abs_nonneg _))
    _ = _ := by ring

theorem sec1_shift_y {k : ℕ} {X H x m G s s' : ℝ} (hX : 0 < X) (hH : 0 < H) (hHX : H ≤ X)
    (hm : 0 < m) (hx : x ∈ Icc X (X + H))
    (hG : ∀ σ ∈ uIcc s s', ∀ t ∈ Icc X (X + H),
      ‖F.K₁ k (m * t * exp σ)‖ ≤ G ∧ ‖F.K₂ k (m * t * exp σ)‖ ≤ G) :
    ‖F.sec1 k X H (exp s) x m - F.sec1 k X H (exp s') x m‖ ≤ 3 * G * |s - s'| := by
  have hg0 : 0 ≤ G := (norm_nonneg _).trans (hG s left_mem_uIcc X ⟨le_rfl, by linarith⟩).1
  have hθ : 0 ≤ (x - X) / X := div_nonneg (sub_nonneg.mpr hx.1) hX.le
  have hθ1 : (x - X) / X ≤ 1 := (div_le_one hX).mpr (by linarith [hx.2])
  have one : ∀ t ∈ Icc X (X + H), ‖F.K k (m * exp s * t) - F.K k (m * exp s' * t)‖ ≤ G * |s - s'| := by
    intro t ht
    have hc : 0 < m * t := mul_pos hm (hX.trans_le ht.1)
    have h := mvt_le' (g := fun σ => F.K k (m * t * exp σ)) (a := s') (b := s)
      (fun σ _ => hasDerivAt_exp hc) (fun σ hσ => (hG σ (by rwa [uIcc_comm]) t ht).1)
    rw [show m * exp s * t = m * t * exp s by ring, show m * exp s' * t = m * t * exp s' by ring]
    exact h
  have hXm : X ∈ Icc X (X + H) := ⟨le_rfl, by linarith⟩
  have two : ‖F.K₁ k (m * exp s * X) - F.K₁ k (m * exp s' * X)‖ ≤ G * |s - s'| := by
    have hc : 0 < m * X := mul_pos hm hX
    have hD (σ : ℝ) : HasDerivAt (fun u => F.K₁ k (m * X * exp u))
        (F.K₂ k (m * X * exp σ)) σ := by
      have h := (F.dK₁ k _ (mul_pos hc (exp_pos σ))).scomp σ ((Real.hasDerivAt_exp σ).const_mul (m * X))
      refine h.congr_deriv ?_
      rw [Complex.real_smul]
      have hn : ((m * X * exp σ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (mul_pos hc (exp_pos σ)).ne'
      exact mul_div_cancel₀ _ hn
    have h := mvt_le' (g := fun σ => F.K₁ k (m * X * exp σ)) (a := s') (b := s)
      (fun σ _ => hD σ) (fun σ hσ => (hG σ (by rwa [uIcc_comm]) X hXm).2)
    rw [show m * exp s * X = m * X * exp s by ring, show m * exp s' * X = m * X * exp s' by ring]
    exact h
  have heq : F.sec1 k X H (exp s) x m - F.sec1 k X H (exp s') x m =
      (F.K k (m * exp s * x) - F.K k (m * exp s' * x)) -
        (F.K k (m * exp s * X) - F.K k (m * exp s' * X)) -
        ((x - X) / X) • (F.K₁ k (m * exp s * X) - F.K₁ k (m * exp s' * X)) := by
    simp only [sec1, Complex.real_smul, Complex.ofReal_div]
    ring
  rw [heq]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hθ]
  calc _ ≤ G * |s - s'| + G * |s - s'| + ((x - X) / X) * (G * |s - s'|) :=
      add_le_add ((norm_sub_le _ _).trans (add_le_add (one x hx) (one X hXm)))
        (mul_le_mul_of_nonneg_left two hθ)
    _ ≤ G * |s - s'| + G * |s - s'| + 1 * (G * |s - s'|) := by gcongr
    _ = _ := by ring

theorem kap_ofReal_integrableOn : IntegrableOn (fun z => (kap z : ℂ)) (Icc (0 : ℝ) 1) :=
  kap_integrableOn.ofReal

theorem kap_integral_sub_affine {Gf : ℝ → ℂ} (hG : IntegrableOn (fun z => (kap z : ℂ) * Gf z) (Icc (0 : ℝ) 1))
    (c v : ℂ) :
    ∫ z in Icc (0 : ℝ) 1, (kap z : ℂ) * (Gf z - c - (z : ℂ) * v) = (∫ z in Icc (0 : ℝ) 1, (kap z : ℂ) * Gf z) - c := by
  have h1 : IntegrableOn (fun z => (kap z : ℂ) * c) (Icc (0 : ℝ) 1) := kap_ofReal_integrableOn.mul_const c
  have h2 : IntegrableOn (fun z => (kap z : ℂ) * ((z : ℂ) * v)) (Icc (0 : ℝ) 1) := by
    have : IntegrableOn (fun z => (kap z : ℂ) * (z : ℂ)) (Icc (0 : ℝ) 1) :=
      kap_ofReal_integrableOn.mul_continuousOn (by fun_prop) isCompact_Icc
    have h3 : IntegrableOn (fun z => (kap z : ℂ) * (z : ℂ) * v) (Icc (0 : ℝ) 1) := this.mul_const v
    exact IntegrableOn.congr_fun h3 (fun z _ => by ring) measurableSet_Icc
  have e : (fun z => (kap z : ℂ) * (Gf z - c - (z : ℂ) * v)) =
      fun z => (kap z : ℂ) * Gf z - (kap z : ℂ) * c - (kap z : ℂ) * ((z : ℂ) * v) := by
    funext z; ring
  have h12 : IntegrableOn (fun z => (kap z : ℂ) * Gf z - (kap z : ℂ) * c) (Icc (0 : ℝ) 1) := hG.sub h1
  rw [e, integral_sub h12 h2, integral_sub hG h1, integral_mul_const]
  have i1 : ∫ z in Icc (0 : ℝ) 1, (kap z : ℂ) = 1 := by
    rw [integral_complex_ofReal, kap_integral_one]; simp
  have i2 : ∫ z in Icc (0 : ℝ) 1, (kap z : ℂ) * ((z : ℂ) * v) = 0 := by
    have : (fun z : ℝ => (kap z : ℂ) * ((z : ℂ) * v)) = fun z => ((kap z * z : ℝ) : ℂ) * v := by
      funext z; push_cast; ring
    rw [this, integral_mul_const, integral_complex_ofReal, kap_integral_mul]; simp
  rw [i1, i2]; ring

theorem del2_integrable {k : ℕ} {Bs y m : ℝ} (hBs : 0 ≤ Bs) (hy : 0 < y) (hm : 0 < m) :
    IntegrableOn (fun z => (kap z : ℂ) * F.K k (y * (m + Bs * z))) (Icc (0 : ℝ) 1) := by
  refine kap_ofReal_integrableOn.mul_continuousOn ?_ isCompact_Icc
  intro z hz
  have hpos : 0 < y * (m + Bs * z) := mul_pos hy (by nlinarith [hz.1])
  exact ((F.dK k _ hpos).continuousAt.comp (f := fun z => y * (m + Bs * z)) (by fun_prop)).continuousWithinAt

theorem del2_le {k : ℕ} {Bs y m G : ℝ} (hBs : 0 < Bs) (hy : 0 < y) (hm : 0 < m) (hT : 1 ≤ F.T k)
    (hG : ∀ t ∈ Icc m (m + Bs), ‖F.K₁ k (y * t)‖ ≤ G * F.T k ∧ ‖F.K₂ k (y * t)‖ ≤ G * F.T k ^ 2) :
    ‖F.del2 k Bs y m‖ ≤ 18 * G * min ((Bs / m * F.T k) ^ 2) (Bs / m * F.T k) := by
  have hT0 : 0 < F.T k := by linarith
  have hG0 : 0 ≤ G := by
    have := (hG m ⟨le_rfl, by linarith⟩).1
    exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans this) hT0
  have hpos : ∀ t ∈ Icc m (m + Bs), 0 < t := fun t ht => hm.trans_le ht.1
  have hd : ∀ t ∈ Icc m (m + Bs), HasDerivAt (fun t => F.K k (y * t)) (F.K₁ k (y * t) / t) t :=
    fun t ht => hasDerivAt_mul hy (hpos t ht)
  have hd₁ : ∀ t ∈ Icc m (m + Bs), HasDerivAt (fun t => F.K₁ k (y * t) / t)
      ((F.K₂ k (y * t) - F.K₁ k (y * t)) / (t : ℂ) ^ 2) t :=
    fun t ht => hasDerivAt_mul₁ hy (hpos t ht)
  have hb1 : ∀ t ∈ Icc m (m + Bs), ‖F.K₁ k (y * t) / (t : ℂ)‖ ≤ G * F.T k / m := by
    intro t ht
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hpos t ht).le]
    calc ‖F.K₁ k (y * t)‖ / t ≤ G * F.T k / t := div_le_div_of_nonneg_right (hG t ht).1 (hpos t ht).le
      _ ≤ G * F.T k / m := div_le_div_of_nonneg_left (by positivity) hm ht.1
  have hb2 : ∀ t ∈ Icc m (m + Bs), ‖(F.K₂ k (y * t) - F.K₁ k (y * t)) / (t : ℂ) ^ 2‖ ≤
      2 * G * F.T k ^ 2 / m ^ 2 := by
    intro t ht
    have ht0 := hpos t ht
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0.le]
    have h1 : ‖F.K₂ k (y * t) - F.K₁ k (y * t)‖ ≤ 2 * G * F.T k ^ 2 := by
      refine (norm_sub_le _ _).trans ?_
      have := (hG t ht).1
      have := (hG t ht).2
      have : G * F.T k ≤ G * F.T k ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hG0
      linarith
    calc ‖F.K₂ k (y * t) - F.K₁ k (y * t)‖ / t ^ 2 ≤ 2 * G * F.T k ^ 2 / t ^ 2 :=
          div_le_div_of_nonneg_right h1 (by positivity)
      _ ≤ 2 * G * F.T k ^ 2 / m ^ 2 := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        exact pow_le_pow_left₀ hm.le ht.1 2
  have hint := F.del2_integrable (k := k) hBs.le hy hm
  have hz : ∀ z ∈ Icc (0 : ℝ) 1, m + Bs * z ∈ Icc m (m + Bs) := fun z hz =>
    ⟨by nlinarith [hz.1], by nlinarith [hz.2]⟩
  have hvol : volume.real (Icc (0 : ℝ) 1) = 1 := by simp
  have hfin : volume (Icc (0 : ℝ) 1) < ⊤ := measure_Icc_lt_top
  rw [mul_min_of_nonneg _ _ (by positivity)]
  refine le_min ?_ ?_
  · have e := kap_integral_sub_affine hint (F.K k (y * m)) ((Bs : ℂ) * (F.K₁ k (y * m) / m))
    unfold del2
    rw [← e]
    refine (norm_setIntegral_le_of_norm_le_const hfin (C := 9 * (2 * G * F.T k ^ 2 / m ^ 2 * Bs ^ 2)) ?_).trans
      (le_of_eq ?_)
    · intro z hzz
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul (abs_kap_le z) ?_ (norm_nonneg _) (by norm_num)
      have hmz := hz z hzz
      have t1 := taylor_le hmz.1 (fun t ht => hd t ⟨ht.1, ht.2.trans hmz.2⟩)
        (fun t ht => hd₁ t ⟨ht.1, ht.2.trans hmz.2⟩) (fun t ht => hb2 t ⟨ht.1, ht.2.trans hmz.2⟩)
      have hq : (m + Bs * z - m) ^ 2 ≤ Bs ^ 2 := by
        rw [show m + Bs * z - m = Bs * z by ring, mul_pow]
        exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hzz.1 hzz.2)
      have e2 : F.K k (y * (m + Bs * z)) - F.K k (y * m) - (z : ℂ) * ((Bs : ℂ) * (F.K₁ k (y * m) / m)) =
          F.K k (y * (m + Bs * z)) - F.K k (y * m) - (m + Bs * z - m) • (F.K₁ k (y * m) / m) := by
        rw [Complex.real_smul]; push_cast; ring
      rw [e2]
      exact t1.trans (mul_le_mul_of_nonneg_left hq (by positivity))
    · rw [hvol]; field_simp; ring
  · have e := kap_integral_sub_affine hint (F.K k (y * m)) 0
    simp only [mul_zero, sub_zero] at e
    unfold del2
    rw [← e]
    refine (norm_setIntegral_le_of_norm_le_const hfin (C := 9 * (G * F.T k / m * Bs)) ?_).trans ?_
    · intro z hzz
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul (abs_kap_le z) ?_ (norm_nonneg _) (by norm_num)
      have hmz := hz z hzz
      have t1 := mvt_le hmz.1 (fun t ht => hd t ⟨ht.1, ht.2.trans hmz.2⟩)
        (fun t ht => hb1 t ⟨ht.1, ht.2.trans hmz.2⟩)
      refine t1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      nlinarith [hzz.2]
    · rw [hvol]
      have h0 : 0 ≤ G * (Bs / m * F.T k) := by positivity
      have e3 : 9 * (G * F.T k / m * Bs) * 1 = 9 * (G * (Bs / m * F.T k)) := by ring
      linarith

theorem del2_shift_y {k : ℕ} {Bs m G s s' : ℝ} (hBs : 0 < Bs) (hm : 0 < m)
    (hG : ∀ σ ∈ uIcc s s', ∀ t ∈ Icc m (m + Bs), ‖F.K₁ k (t * exp σ)‖ ≤ G) :
    ‖F.del2 k Bs (exp s) m - F.del2 k Bs (exp s') m‖ ≤ 10 * G * |s - s'| := by
  have one : ∀ t ∈ Icc m (m + Bs), ‖F.K k (exp s * t) - F.K k (exp s' * t)‖ ≤ G * |s - s'| := by
    intro t ht
    have hc : 0 < t := hm.trans_le ht.1
    have h := mvt_le' (g := fun σ => F.K k (t * exp σ)) (a := s') (b := s)
      (fun σ _ => hasDerivAt_exp hc) (fun σ hσ => hG σ (by rwa [uIcc_comm]) t ht)
    rw [mul_comm (exp s), mul_comm (exp s')]
    exact h
  have hG0 : 0 ≤ G * |s - s'| := (norm_nonneg _).trans (one m ⟨le_rfl, by linarith⟩)
  have hz : ∀ z ∈ Icc (0 : ℝ) 1, m + Bs * z ∈ Icc m (m + Bs) := fun z hz =>
    ⟨by nlinarith [hz.1], by nlinarith [hz.2]⟩
  unfold del2
  have i1 := F.del2_integrable (k := k) hBs.le (exp_pos s) hm
  have i2 := F.del2_integrable (k := k) hBs.le (exp_pos s') hm
  have key : (∫ z in Icc (0 : ℝ) 1, (kap z : ℂ) * F.K k (exp s * (m + Bs * z))) - F.K k (exp s * m) -
      ((∫ z in Icc (0 : ℝ) 1, (kap z : ℂ) * F.K k (exp s' * (m + Bs * z))) - F.K k (exp s' * m)) =
      (∫ z in Icc (0 : ℝ) 1, (kap z : ℂ) * (F.K k (exp s * (m + Bs * z)) - F.K k (exp s' * (m + Bs * z)))) -
        (F.K k (exp s * m) - F.K k (exp s' * m)) := by
    rw [show (fun z => (kap z : ℂ) * (F.K k (exp s * (m + Bs * z)) - F.K k (exp s' * (m + Bs * z)))) =
      fun z => (kap z : ℂ) * F.K k (exp s * (m + Bs * z)) - (kap z : ℂ) * F.K k (exp s' * (m + Bs * z)) by
        funext z; ring, integral_sub i1 i2]
    ring
  rw [key]
  have hvol : volume.real (Icc (0 : ℝ) 1) = 1 := by simp
  refine (norm_sub_le _ _).trans ?_
  have b1 := norm_setIntegral_le_of_norm_le_const (μ := volume) measure_Icc_lt_top
    (f := fun z => (kap z : ℂ) * (F.K k (exp s * (m + Bs * z)) - F.K k (exp s' * (m + Bs * z))))
    (C := 9 * (G * |s - s'|)) (fun z hzz => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (abs_kap_le z) (one _ (hz z hzz)) (norm_nonneg _) (by norm_num))
  rw [hvol] at b1
  have b2 := one m ⟨le_rfl, by linarith⟩
  linarith

end KernelFamily

end Selberg.Interpolation
