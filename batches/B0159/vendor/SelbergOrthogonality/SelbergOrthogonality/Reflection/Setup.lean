module

public import SelbergDefinitions.Reflection.Setup
public import SelbergOrthogonality.Reflection.Analytic

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Set Topology
open scoped ComplexConjugate

namespace Selberg.Reflection

@[simp] lemma pt_re (x t : ℝ) : (pt x t).re = x := by simp [pt]

@[simp] lemma pt_im (x t : ℝ) : (pt x t).im = t := by simp [pt]

lemma conj_pt (x t : ℝ) : conj (pt x t) = pt x (-t) := by
  apply Complex.ext <;> simp

lemma neg_pt (x t : ℝ) : -pt x t = pt (-x) (-t) := by
  apply Complex.ext <;> simp

lemma eq_pt (z : ℂ) : z = pt z.re z.im := by
  apply Complex.ext <;> simp

namespace GammaData

variable {ι : Type*} {P : Params} {X : Chars ι} (Γ : GammaData P X)

lemma ℓ_pos (i : ι) (t : ℝ) : 0 < Γ.ℓ i t := lt_of_lt_of_le one_pos (Γ.ℓ_one i t)

lemma Rb_eq_R (D : ι → ℂ → ℂ) (i : ι) (t : ℝ) :
    Γ.Rb (fun j s => D j (pt P.θ s)) (fun j s => D j (pt (-P.θ) s)) i t = Γ.R D i (pt P.θ t) := by
  simp only [Rb, R, B, neg_pt]

lemma norm_G_bar (i : ι) (t : ℝ) :
    ‖Γ.G (X.bar i) (1 / 2 + pt (-P.θ) (-t))‖ = ‖Γ.G i (1 / 2 + pt (-P.θ) t)‖ := by
  rw [Γ.G_bar i _ (by simp), norm_conj]
  congr 2
  rw [map_add, conj_pt]
  simp [map_ofNat]

lemma norm_Rb_le {Dp Dm : ι → ℝ → ℂ} (h : Γ.Ball Dp Dm) (i : ι) (t : ℝ) :
    ‖Γ.Rb Dp Dm i t‖ ≤ Γ.E i t := by
  have hG := Γ.G_ne i (1 / 2 + pt P.θ t) (by simp; linarith [P.θ_pos])
  have hGp : 0 < ‖Γ.G i (1 / 2 + pt P.θ t)‖ := norm_pos_iff.mpr hG
  have h4 := Γ.G4 i t
  have hre : (Dm i t).re - (Dp i t).re ≤ 2 * P.θ * P.r * Γ.ℓ i t := by
    have := h.diff i t
    have h1 : (Dm i t - Dp i t).re ≤ ‖Dm i t - Dp i t‖ := Complex.re_le_norm _
    rw [norm_sub_rev] at h1
    simp only [Complex.sub_re] at h1
    linarith
  simp only [Rb, norm_div, norm_mul, Γ.ω_norm, one_mul, Complex.norm_exp, norm_G_bar,
    h.sym_m, Complex.conj_re]
  rw [div_le_iff₀ (mul_pos hGp (Real.exp_pos _))]
  calc ‖Γ.G i (1 / 2 + pt (-P.θ) t)‖ * Real.exp (Dm i t).re
      = ‖Γ.G i (1 / 2 + pt (-P.θ) t)‖ * Real.exp (2 * P.θ * P.r * Γ.ℓ i t) *
          Real.exp ((Dm i t).re - 2 * P.θ * P.r * Γ.ℓ i t) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ Γ.E i t * ‖Γ.G i (1 / 2 + pt P.θ t)‖ * Real.exp ((Dp i t).re) := by
        rw [mul_comm ‖_‖ (Real.exp _)]
        apply mul_le_mul h4 (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le
          (mul_nonneg (Γ.E_nonneg i t) (norm_nonneg _))
    _ = Γ.E i t * (‖Γ.G i (1 / 2 + pt P.θ t)‖ * Real.exp (Dp i t).re) := by ring

lemma norm_Rb_le_half {Dp Dm : ι → ℝ → ℂ} (h : Γ.Ball Dp Dm) (i : ι) (t : ℝ) :
    ‖Γ.Rb Dp Dm i t‖ ≤ 1 / 2 := (Γ.norm_Rb_le h i t).trans (Γ.E_half i t)

lemma norm_fb_le {Dp Dm : ι → ℝ → ℂ} (h : Γ.Ball Dp Dm) (i : ι) (t : ℝ) :
    ‖Γ.fb Dp Dm i t‖ ≤ 2 * Γ.E i t := by
  have h1 := Complex.norm_log_one_add_half_le_self (Γ.norm_Rb_le_half h i t)
  have h2 := Γ.norm_Rb_le h i t
  simp only [fb]
  nlinarith [norm_nonneg (Γ.Rb Dp Dm i t)]

lemma Rb_eq_mul (Dp Dm : ι → ℝ → ℂ) (i : ι) (t : ℝ) :
    Γ.Rb Dp Dm i t = (Γ.ω i * Γ.G (X.bar i) (1 / 2 + pt (-P.θ) (-t)) / Γ.G i (1 / 2 + pt P.θ t)) *
      cexp (Dm (X.bar i) (-t) - Dp i t) := by
  rw [Complex.exp_sub, Rb]
  ring

lemma norm_Rb_sub_le {Dp Dm Dp' Dm' : ι → ℝ → ℂ} (h : Γ.Ball Dp Dm) (h' : Γ.Ball Dp' Dm') {ε : ℝ}
    (hp : ∀ j s, ‖Dp j s - Dp' j s‖ ≤ ε * Γ.ℓ j s) (hm : ∀ j s, ‖Dm j s - Dm' j s‖ ≤ ε * Γ.ℓ j s)
    (i : ι) (t : ℝ) :
    ‖Γ.Rb Dp Dm i t - Γ.Rb Dp' Dm' i t‖ ≤ Γ.E i t * (2 * ε * Γ.ℓ i t) := by
  set c := Γ.ω i * Γ.G (X.bar i) (1 / 2 + pt (-P.θ) (-t)) / Γ.G i (1 / 2 + pt P.θ t)
  set a := Dm (X.bar i) (-t) - Dp i t
  set b := Dm' (X.bar i) (-t) - Dp' i t
  have hR : ‖c‖ * ‖cexp a‖ ≤ Γ.E i t := by
    rw [← norm_mul]; have := Γ.norm_Rb_le h i t; rwa [Rb_eq_mul] at this
  have hR' : ‖c‖ * ‖cexp b‖ ≤ Γ.E i t := by
    rw [← norm_mul]; have := Γ.norm_Rb_le h' i t; rwa [Rb_eq_mul] at this
  have hab : ‖a - b‖ ≤ 2 * ε * Γ.ℓ i t := by
    calc ‖a - b‖ = ‖(Dm (X.bar i) (-t) - Dm' (X.bar i) (-t)) - (Dp i t - Dp' i t)‖ := by
          congr 1; simp only [a, b]; ring
      _ ≤ ‖Dm (X.bar i) (-t) - Dm' (X.bar i) (-t)‖ + ‖Dp i t - Dp' i t‖ := norm_sub_le _ _
      _ ≤ ε * Γ.ℓ (X.bar i) (-t) + ε * Γ.ℓ i t := add_le_add (hm _ _) (hp _ _)
      _ = 2 * ε * Γ.ℓ i t := by rw [Γ.ℓ_bar, Γ.ℓ_even]; ring
  rw [Rb_eq_mul, Rb_eq_mul, ← mul_sub, norm_mul]
  calc ‖c‖ * ‖cexp a - cexp b‖ ≤ ‖c‖ * (max ‖cexp a‖ ‖cexp b‖ * ‖a - b‖) := by
        gcongr; exact norm_exp_sub_exp_le a b
    _ = max (‖c‖ * ‖cexp a‖) (‖c‖ * ‖cexp b‖) * ‖a - b‖ := by
        rw [← mul_assoc, mul_max_of_nonneg _ _ (norm_nonneg _)]
    _ ≤ Γ.E i t * (2 * ε * Γ.ℓ i t) := by
        gcongr
        · exact Γ.E_nonneg i t
        · exact max_le hR hR'

lemma norm_fb_sub_le {Dp Dm Dp' Dm' : ι → ℝ → ℂ} (h : Γ.Ball Dp Dm) (h' : Γ.Ball Dp' Dm') {ε : ℝ}
    (hp : ∀ j s, ‖Dp j s - Dp' j s‖ ≤ ε * Γ.ℓ j s) (hm : ∀ j s, ‖Dm j s - Dm' j s‖ ≤ ε * Γ.ℓ j s)
    (i : ι) (t : ℝ) :
    ‖Γ.fb Dp Dm i t - Γ.fb Dp' Dm' i t‖ ≤ 4 * Γ.E i t * Γ.ℓ i t * ε := by
  have h1 := norm_log_one_add_sub_le (Γ.norm_Rb_le_half h i t) (Γ.norm_Rb_le_half h' i t)
  have h2 := Γ.norm_Rb_sub_le h h' hp hm i t
  simp only [fb]
  nlinarith

end GammaData

end Selberg.Reflection
