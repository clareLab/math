module

public import SelbergDefinitions.Artin.MovingPhase
public import SelbergOrthogonality.Reflection.SolLambda

@[expose] public section

noncomputable section

open Complex Filter Topology
open scoped ComplexConjugate

namespace Selberg.Reflection

theorem exp_lift {g g' : ℝ → ℂ} (hg : ∀ t, HasDerivAt g (g' t) t) (hne : ∀ t, g t ≠ 0)
    (hc : Continuous fun t => g' t / g t) (t : ℝ) :
    g t = ‖g t‖ * cexp (((g 0).arg + (∫ s in (0 : ℝ)..t, g' s / g s).im) * I) := by
  set L : ℝ → ℂ := fun t => (Real.log ‖g 0‖ : ℂ) + (g 0).arg * I + ∫ s in (0 : ℝ)..t, g' s / g s
  have hL : ∀ t, HasDerivAt L (g' t / g t) t := fun t =>
    ((hc.integral_hasStrictDerivAt 0 t).hasDerivAt).const_add _
  have hh : ∀ t, HasDerivAt (fun t => g t * cexp (-L t)) 0 t := fun t => by
    have := (hg t).mul ((hL t).neg.cexp)
    convert this using 1
    field_simp [hne t]
    ring
  have hconst : ∀ t, g t * cexp (-L t) = g 0 * cexp (-L 0) := fun t =>
    is_const_of_deriv_eq_zero (fun t => (hh t).differentiableAt) (fun t => (hh t).deriv) t 0
  have hL0 : cexp (L 0) = g 0 := by
    have hpos := norm_pos_iff.mpr (hne 0)
    simp only [L, intervalIntegral.integral_same, add_zero, Complex.exp_add]
    rw [← Complex.ofReal_exp, Real.exp_log hpos, norm_mul_exp_arg_mul_I]
  have hgL : g t = cexp (L t) := by
    have h1 := hconst t
    rw [← hL0, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero] at h1
    have h2 : g t = g t * cexp (-L t) * cexp (L t) := by
      rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    rw [h2, h1, one_mul]
  rw [hgL, Complex.norm_exp]
  conv_lhs => rw [← Complex.re_add_im (L t), Complex.exp_add]
  rw [← Complex.ofReal_exp]
  congr 2
  simp only [L, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_im, mul_one, Complex.I_re, mul_zero, zero_add]
  push_cast
  ring

namespace GammaData

variable {ι : Type*} {P : Params} {X : Chars ι} (Γ : GammaData P X)

lemma half_pt_re (t : ℝ) : 1 / 2 - P.θ ≤ (1 / 2 + pt 0 t : ℂ).re := by
  simp; linarith [P.θ_pos]

lemma G_path_hasDerivAt (i : ι) (t : ℝ) :
    HasDerivAt (fun t : ℝ => Γ.G i (1 / 2 + pt 0 t)) (deriv (Γ.G i) (1 / 2 + pt 0 t) * I) t := by
  have hG := (Γ.G_an i _ (half_pt_re (P := P) t)).differentiableAt.hasDerivAt
  have hp : HasDerivAt (fun t : ℝ => (1 / 2 : ℂ) + pt 0 t) I t := by
    have : (fun t : ℝ => (1 / 2 : ℂ) + pt 0 t) = fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * I := by
      funext t; simp [pt]
    rw [this]
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const I).const_add (1 / 2 : ℂ)
  exact hG.comp t hp

lemma lgG_continuous (i : ι) : Continuous (Γ.lgG i) := by
  have hp : Continuous fun t : ℝ => (1 / 2 : ℂ) + pt 0 t := by unfold pt; fun_prop
  have hd : Continuous fun t : ℝ => deriv (Γ.G i) (1 / 2 + pt 0 t) := by
    rw [continuous_iff_continuousAt]
    intro t
    exact ContinuousAt.comp (g := deriv (Γ.G i)) (f := fun t : ℝ => (1 / 2 : ℂ) + pt 0 t)
      ((Γ.G_an i _ (half_pt_re (P := P) t)).deriv.continuousAt) hp.continuousAt
  have hg : Continuous fun t : ℝ => Γ.G i (1 / 2 + pt 0 t) := by
    rw [continuous_iff_continuousAt]
    intro t
    exact ContinuousAt.comp (g := Γ.G i) (f := fun t : ℝ => (1 / 2 : ℂ) + pt 0 t)
      ((Γ.G_an i _ (half_pt_re (P := P) t)).continuousAt) hp.continuousAt
  exact (hd.mul continuous_const).div hg fun t => Γ.G_ne i _ (half_pt_re (P := P) t)

lemma G_eq_thG (i : ι) (t : ℝ) :
    Γ.G i (1 / 2 + pt 0 t) = ‖Γ.G i (1 / 2 + pt 0 t)‖ * cexp (Γ.thG i t * I) := by
  have := exp_lift (g := fun t : ℝ => Γ.G i (1 / 2 + pt 0 t))
    (fun t => Γ.G_path_hasDerivAt i t) (fun t => Γ.G_ne i _ (half_pt_re (P := P) t))
    (Γ.lgG_continuous i) t
  have e : ((Γ.thG i t : ℝ) : ℂ) = ((Γ.G i (1 / 2 + pt 0 0)).arg : ℂ) +
      ((∫ s in (0 : ℝ)..t, Γ.lgG i s).im : ℂ) := by
    unfold thG; push_cast; rfl
  rw [e]
  exact this

lemma thG_hasDerivAt (i : ι) (t : ℝ) :
    HasDerivAt (Γ.thG i) ((deriv (Γ.G i) (1 / 2 + pt 0 t) / Γ.G i (1 / 2 + pt 0 t)).re) t := by
  have h := ((Γ.lgG_continuous i).integral_hasStrictDerivAt 0 t).hasDerivAt
  have him := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h).const_add
    (Γ.G i (1 / 2 + pt 0 0)).arg
  simp only [Function.comp_def, Complex.imCLM_apply, lgG] at him
  rw [mul_comm (deriv (Γ.G i) (1 / 2 + pt 0 t)) I, mul_div_assoc, I_mul_im] at him
  exact him

end GammaData

namespace Sol

variable {ι : Type*} {P : Params} {X : Chars ι} {Γ : GammaData P X} (F : Sol Γ)

lemma pt_mem (t : ℝ) : pt 0 t ∈ {z : ℂ | F.lo < z.re} := by
  show F.lo < (pt 0 t).re
  rw [pt_re]; linarith [F.lo_lt_θ, P.θ_pos]

lemma D_path_hasDerivAt (i : ι) (t : ℝ) :
    HasDerivAt (fun t : ℝ => F.D i (pt 0 t)) (deriv (F.D i) (pt 0 t) * I) t :=
  (F.D_hasDerivAt i (F.pt_mem t)).comp t (path_hasDerivAt t)

lemma phase_hasDerivAt (i : ι) (t : ℝ) :
    HasDerivAt (F.phase i) ((deriv (Γ.G i) (1 / 2 + pt 0 t) / Γ.G i (1 / 2 + pt 0 t)).re +
      (deriv (F.D i) (pt 0 t)).re) t := by
  have h1 := Γ.thG_hasDerivAt i t
  have h2 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (F.D_path_hasDerivAt i t)
  simp only [Function.comp_def, Complex.imCLM_apply] at h2
  rw [mul_comm, I_mul_im] at h2
  exact h1.add h2

lemma phase_deriv_ge (i : ι) (t : ℝ) :
    Γ.ℓ i t / 2 ≤ (deriv (Γ.G i) (1 / 2 + pt 0 t) / Γ.G i (1 / 2 + pt 0 t)).re +
      (deriv (F.D i) (pt 0 t)).re := by
  have hl := F.logderiv_re i (z := pt 0 t) (by simp; linarith [P.θ_pos])
  rw [F.logderiv_eq i (by simp; linarith [P.θ_pos]), Complex.add_re] at hl
  simpa using hl

lemma exp_re_im (w : ℂ) : cexp w = (Real.exp w.re : ℂ) * cexp (w.im * I) := by
  conv_lhs => rw [← Complex.re_add_im w]
  rw [Complex.exp_add, Complex.ofReal_exp]

lemma B_eq_phase (i : ι) (t : ℝ) :
    Γ.B F.D i (pt 0 t) = ‖Γ.B F.D i (pt 0 t)‖ * cexp (F.phase i t * I) := by
  unfold GammaData.B phase
  have hG := Γ.G_eq_thG i t
  set g := Γ.G i (1 / 2 + pt 0 t)
  set d := F.D i (pt 0 t)
  have e : g * cexp d = (‖g‖ * cexp (Γ.thG i t * I)) * ((Real.exp d.re : ℂ) * cexp (d.im * I)) := by
    rw [← exp_re_im]; exact congrArg (· * cexp d) hG
  rw [norm_mul, Complex.norm_exp, e]
  push_cast
  rw [show ((Γ.thG i t : ℂ) + (d.im : ℂ)) * I = (Γ.thG i t : ℂ) * I + (d.im : ℂ) * I by ring,
    Complex.exp_add]
  ring

lemma R_eq_phase (i : ι) (t : ℝ) :
    Γ.R F.D i (pt 0 t) = Γ.ω i * cexp (-(2 * F.phase i t * I)) := by
  have hB := F.B_ne i (z := pt 0 t) (by simp; linarith [P.θ_pos])
  have e : Γ.B F.D (X.bar i) (-pt 0 t) = conj (Γ.B F.D i (pt 0 t)) := by
    rw [← F.B_conj i (by simp; linarith [P.θ_pos]), conj_pt, neg_pt]
    simp
  unfold GammaData.R
  rw [e]
  have h1 := F.B_eq_phase i t
  set b := Γ.B F.D i (pt 0 t)
  set r : ℂ := (‖b‖ : ℂ) with hr
  have hr0 : r ≠ 0 := by rw [hr]; exact_mod_cast (norm_pos_iff.mpr hB).ne'
  set φ : ℂ := (F.phase i t : ℂ)
  have hcb : conj b = r * cexp (-(φ * I)) := by
    rw [h1, map_mul, ← Complex.exp_conj, hr, Complex.conj_ofReal, map_mul, Complex.conj_ofReal,
      Complex.conj_I, mul_neg]
  have key : cexp (-(φ * I)) = cexp (-(2 * φ * I)) * cexp (φ * I) := by
    rw [← Complex.exp_add]; ring_nf
  rw [hcb, h1, key]
  have := Complex.exp_ne_zero (φ * I)
  field_simp

theorem Lam_line_zero_iff (i : ι) (t : ℝ) :
    F.Lam i (1 / 2 + pt 0 t) = 0 ↔ ∃ n : ℤ, F.phase i t = Γ.c0 i + n * Real.pi := by
  have hθ := P.θ_pos
  rw [F.Lam_half_add, F.Lz_eq_Xi i (by simp; linarith), F.Xi_eq_mul i (by simp; linarith)]
  have hB := F.B_ne i (z := pt 0 t) (by simp; linarith)
  have hR : Γ.R F.D i (pt 0 t) = -1 ↔ ∃ n : ℤ, F.phase i t = Γ.c0 i + n * Real.pi := by
    rw [F.R_eq_phase]
    have hω := Γ.ω_norm i
    have hω' : -Γ.ω i = cexp (((-Γ.ω i).arg : ℂ) * I) := by
      have := norm_mul_exp_arg_mul_I (-Γ.ω i)
      rw [norm_neg, hω, Complex.ofReal_one, one_mul] at this
      exact this.symm
    set x : ℂ := 2 * F.phase i t * I
    have hx : cexp (-x) * cexp x = 1 := by rw [← Complex.exp_add]; simp
    constructor
    · intro h
      have h3 : cexp x = -Γ.ω i := by linear_combination (cexp x) * h - Γ.ω i * hx
      rw [hω'] at h3
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h3
      refine ⟨n, ?_⟩
      have := congrArg Complex.im hn
      simp [x, Complex.mul_im] at this
      unfold GammaData.c0
      linarith
    · rintro ⟨n, hn⟩
      have h2 : cexp x = -Γ.ω i := by
        rw [hω', Complex.exp_eq_exp_iff_exists_int]
        refine ⟨n, ?_⟩
        simp only [x]
        rw [hn]
        unfold GammaData.c0
        push_cast
        ring
      linear_combination (-1) * hx + cexp (-x) * h2
  rw [← hR]
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h hB
      · linear_combination h
    · exact absurd h (Complex.exp_ne_zero _)
  · intro h
    rw [h]
    ring

lemma phase_deriv_ge_half (i : ι) (t : ℝ) : 1 / 2 ≤ deriv (F.phase i) t := by
  rw [(F.phase_hasDerivAt i t).deriv]
  have := F.phase_deriv_ge i t
  have := Γ.ℓ_one i t
  linarith

lemma phase_differentiable (i : ι) : Differentiable ℝ (F.phase i) :=
  fun t => (F.phase_hasDerivAt i t).differentiableAt

lemma phase_strictMono (i : ι) : StrictMono (F.phase i) :=
  strictMono_of_deriv_pos fun t => by linarith [F.phase_deriv_ge_half i t]

lemma phase_surjective (i : ι) : Function.Surjective (F.phase i) := by
  have hd := F.phase_differentiable i
  have h1 : ∀ t, 0 ≤ t → F.phase i 0 + t / 2 ≤ F.phase i t := fun t ht => by
    have := mul_sub_le_image_sub_of_le_deriv hd (F.phase_deriv_ge_half i) ht
    linarith
  have h2 : ∀ t, t ≤ 0 → F.phase i t ≤ F.phase i 0 + t / 2 := fun t ht => by
    have := mul_sub_le_image_sub_of_le_deriv hd (F.phase_deriv_ge_half i) ht
    linarith
  refine hd.continuous.surjective ?_ ?_
  · refine tendsto_atTop_mono' atTop ?_
      (tendsto_atTop_add_const_left _ (F.phase i 0) (tendsto_id.atTop_div_const two_pos))
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact h1 t ht
  · refine tendsto_atBot_mono' atBot ?_
      (tendsto_atBot_add_const_left _ (F.phase i 0) (tendsto_id.atBot_div_const two_pos))
    filter_upwards [eventually_le_atBot 0] with t ht
    exact h2 t ht

lemma phase_zeroOrd (i : ι) (n : ℤ) : F.phase i (F.zeroOrd i n) = Γ.c0 i + n * Real.pi :=
  Classical.epsilon_spec (F.phase_surjective i (Γ.c0 i + n * Real.pi))

lemma zeroOrd_strictMono (i : ι) : StrictMono (F.zeroOrd i) := fun n m hnm => by
  rw [← (F.phase_strictMono i).lt_iff_lt, F.phase_zeroOrd, F.phase_zeroOrd]
  have : (n : ℝ) < m := by exact_mod_cast hnm
  nlinarith [Real.pi_pos]

theorem Lam_zero_iff (i : ι) (s : ℂ) :
    F.Lam i s = 0 ↔ ∃ n : ℤ, s = 1 / 2 + (F.zeroOrd i n : ℂ) * I := by
  constructor
  · intro h
    have hre := F.Lam_zero_re i h
    have hs : s = 1 / 2 + pt 0 s.im := by
      apply Complex.ext <;> simp [pt, hre]
    rw [hs, F.Lam_line_zero_iff] at h
    obtain ⟨n, hn⟩ := h
    refine ⟨n, ?_⟩
    rw [← F.phase_zeroOrd] at hn
    have := (F.phase_strictMono i).injective hn
    rw [hs, this]
    simp [pt]
  · rintro ⟨n, rfl⟩
    have e : (1 / 2 + (F.zeroOrd i n : ℂ) * I) = 1 / 2 + pt 0 (F.zeroOrd i n) := by simp [pt]
    rw [e, F.Lam_line_zero_iff]
    exact ⟨n, F.phase_zeroOrd i n⟩

theorem Lam_order_one (i : ι) {s : ℂ} (hs : F.Lam i s = 0) : analyticOrderAt (F.Lam i) s = 1 :=
  ((F.Lam_entire i).analyticAt s).analyticOrderAt_eq_one_of_zero_deriv_ne_zero hs
    (F.Lam_deriv_ne i hs)

lemma phase_zero_le (i : ι) : |F.phase i 0| ≤ Real.pi + P.r * Γ.ℓ i 0 := by
  unfold phase GammaData.thG
  simp only [intervalIntegral.integral_same, Complex.zero_im, add_zero]
  have h1 := Complex.abs_arg_le_pi (Γ.G i (1 / 2 + pt 0 0))
  have h2 := F.D_le i (z := pt 0 0) (by rw [pt_re]; linarith [F.lo_lt_θ, P.θ_pos])
  have h3 := Complex.abs_im_le_norm (F.D i (pt 0 0))
  rw [pt_im] at h2
  calc |(Γ.G i (1 / 2 + pt 0 0)).arg + (F.D i (pt 0 0)).im|
      ≤ |(Γ.G i (1 / 2 + pt 0 0)).arg| + |(F.D i (pt 0 0)).im| := abs_add_le _ _
    _ ≤ _ := by linarith

end Sol

end Selberg.Reflection
