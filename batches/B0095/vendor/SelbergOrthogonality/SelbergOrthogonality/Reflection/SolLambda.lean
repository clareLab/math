module

public import SelbergDefinitions.Reflection.SolLambda
public import SelbergOrthogonality.Reflection.Sol

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Set Topology Metric
open scoped ComplexConjugate

namespace Selberg.Reflection

namespace Sol

variable {ι : Type*} {P : Params} {X : Chars ι} {Γ : GammaData P X} (F : Sol Γ)

lemma R_conj (i : ι) {w : ℂ} (hw : |w.re| ≤ P.θ) :
    Γ.R F.D (X.bar i) (conj w) = conj (Γ.R F.D i w) := by
  have h1 : -P.θ ≤ w.re := by have := neg_abs_le w.re; linarith
  have h2 : -P.θ ≤ (-w).re := by have := le_abs_self w.re; simp; linarith
  unfold GammaData.R
  rw [X.bar_bar, Γ.ω_bar, map_div₀, map_mul, F.B_conj i h1]
  have h3 := F.B_conj (X.bar i) h2
  rw [X.bar_bar] at h3
  have e : -(conj w) = conj (-w) := by simp
  rw [e, h3]

lemma f_conj (i : ι) {w : ℂ} (hw0 : 0 < w.re) (hw : w.re ≤ P.θ) :
    Γ.f F.D (X.bar i) (conj w) = conj (Γ.f F.D i w) := by
  unfold GammaData.f
  have hR := F.norm_R_lt i hw0 hw
  have hre : 0 < (1 + Γ.R F.D i w).re := by
    have := Complex.abs_re_le_norm (Γ.R F.D i w)
    have := neg_abs_le (Γ.R F.D i w).re
    simp only [add_re, one_re]
    linarith
  rw [F.R_conj i (by rw [abs_of_pos hw0]; exact hw), ← Complex.log_conj _ (arg_ne_pi_of_re_pos hre),
    map_add, map_one]

lemma Cc_conj {c : ℝ} (hc : P.θ / 8 ≤ c) (hcθ : c ≤ P.θ) (i : ι) (z : ℂ) :
    Γ.Cc F.D c (X.bar i) (conj z) = conj (Γ.Cc F.D c i z) := by
  have hθ := P.θ_pos
  unfold GammaData.Cc
  rw [← integral_conj, ← integral_neg_eq_self]
  congr 1
  funext t
  have e1 := F.f_conj i (w := pt c t) (by simp; linarith) (by simp; linarith)
  have e2 := F.f_conj (X.bar i) (w := pt c t) (by simp; linarith) (by simp; linarith)
  rw [X.bar_bar, conj_pt] at e2
  rw [conj_pt] at e1
  unfold GammaData.Cint
  rw [X.bar_bar, e1, e2]
  simp only [map_mul, map_inv₀, map_sub, map_div₀, map_add, conj_ofReal, map_ofNat, conj_pt]

lemma Cc_eqOn {c : ℝ} (hc : P.θ / 8 ≤ c) (hcθ : c ≤ P.θ) (i : ι) :
    EqOn (Γ.Cc F.D c i) (fun z => (2 * Real.pi : ℂ)⁻¹ *
      (Lint (fun t => Γ.f F.D i (pt c t)) c z +
        Lint (fun t => Γ.f F.D (X.bar i) (pt c t)) c (-z)))
      {z | z.re ≠ c ∧ z.re ≠ -c} := by
  intro z hz
  have L1 := F.f_line i hc hcθ
  have L2 := F.f_line (X.bar i) hc hcθ
  rw [F.Cc_eq i (L1.integrable_div (c := c) hz.1) (L2.integrable_div_add (c := c) hz.2)]
  congr 1
  unfold Lint
  rw [sub_eq_add_neg, ← integral_neg]
  congr 1
  congr 1
  funext t
  have e : -z - pt c t = -(z + pt c t) := by ring
  rw [e, div_neg]

lemma Cc_diff {c : ℝ} (hc : P.θ / 8 ≤ c) (hcθ : c ≤ P.θ) (i : ι) {z : ℂ} (hz1 : z.re ≠ c)
    (hz2 : z.re ≠ -c) : DifferentiableAt ℂ (Γ.Cc F.D c i) z := by
  have L1 := F.f_line i hc hcθ
  have L2 := F.f_line (X.bar i) hc hcθ
  have hU : IsOpen {z : ℂ | z.re ≠ c ∧ z.re ≠ -c} :=
    (isOpen_ne_fun Complex.continuous_re continuous_const).inter
      (isOpen_ne_fun Complex.continuous_re continuous_const)
  have hd1 := (L1.hasDerivAt_Lint hz1).differentiableAt
  have hd2 : DifferentiableAt ℂ (fun z => Lint (fun t => Γ.f F.D (X.bar i) (pt c t)) c (-z)) z :=
    DifferentiableAt.comp (g := Lint (fun t => Γ.f F.D (X.bar i) (pt c t)) c) z
      (L2.hasDerivAt_Lint (z₀ := -z) (by simp; intro h; exact hz2 (by linarith))).differentiableAt
      differentiable_neg.differentiableAt
  exact ((hd1.add hd2).const_mul _).congr_of_eventuallyEq
    (eventually_of_mem (hU.mem_nhds ⟨hz1, hz2⟩) (F.Cc_eqOn hc hcθ i))

lemma Xi_neg (i : ι) (z : ℂ) : F.Xi i z = Γ.ω i * F.Xi (X.bar i) (-z) := by
  unfold Xi
  rw [X.bar_bar, neg_neg, Γ.Cc_neg]
  have := Γ.ω_mul_bar i
  linear_combination (Γ.B F.D i z * cexp (Γ.Cc F.D P.θ i z)) * this.symm

lemma Xi_eq_E1 (i : ι) {z : ℂ} (h1 : P.θ / 4 < z.re) (h2 : z.re < P.θ) :
    F.Xi i z = F.E1 i z := by
  have hθ := P.θ_pos
  unfold Xi E1
  rw [F.Cc_shift_mid i (c := P.θ / 4) (by linarith) h1 h2, Complex.exp_add]
  have hR := F.norm_R_lt i (w := z) (by linarith) h2.le
  have h1R : 1 + Γ.R F.D i z ≠ 0 := by
    intro h
    have : Γ.R F.D i z = -1 := by linear_combination h
    rw [this] at hR
    simp at hR
  have hB := F.B_ne i (z := z) (by linarith)
  unfold GammaData.f
  rw [Complex.exp_log h1R]
  unfold GammaData.R
  field_simp

lemma E1_diff (i : ι) {z : ℂ} (hz : P.θ / 4 < z.re) : DifferentiableAt ℂ (F.E1 i) z := by
  have hθ := P.θ_pos
  exact (F.B_diff i (by linarith)).mul
    (F.Cc_diff (c := P.θ / 4) (by linarith) (by linarith) i (by intro h; linarith)
      (by intro h; linarith)).cexp

lemma Xi_diff (i : ι) {z : ℂ} (hz : |z.re| < P.θ) : DifferentiableAt ℂ (F.Xi i) z := by
  have hθ := P.θ_pos
  have h1 := neg_abs_le z.re
  have h2 := le_abs_self z.re
  have hb : DifferentiableAt ℂ (fun z => Γ.B F.D (X.bar i) (-z)) z :=
    DifferentiableAt.comp (g := Γ.B F.D (X.bar i)) z (F.B_diff _ (by simp; linarith))
      differentiable_neg.differentiableAt
  exact ((F.B_diff i (by linarith)).add (hb.const_mul _)).mul
    (F.Cc_diff (c := P.θ) (by linarith) le_rfl i (by intro h; linarith)
      (by intro h; linarith)).cexp

lemma Lz_eq_E1 (i : ι) {z : ℂ} (hz : P.θ / 4 < z.re) : F.Lz i z = F.E1 i z := by
  have hθ := P.θ_pos
  unfold Lz
  by_cases h : P.θ / 2 ≤ z.re
  · rw [ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right (by intro h'; linarith)]
    exact F.Xi_eq_E1 i hz (by linarith)

lemma Lz_eq_E2 (i : ι) {z : ℂ} (hz : z.re < -(P.θ / 4)) :
    F.Lz i z = Γ.ω i * F.E1 (X.bar i) (-z) := by
  have hθ := P.θ_pos
  unfold Lz
  rw [ite_eq_right (by intro h'; linarith)]
  by_cases h : z.re ≤ -(P.θ / 2)
  · rw [ite_eq_left h]
  · rw [ite_eq_right h, F.Xi_neg i z, F.Xi_eq_E1 _ (by simp; linarith) (by simp; linarith)]

lemma Lz_eq_Xi (i : ι) {z : ℂ} (hz : |z.re| < P.θ / 2) : F.Lz i z = F.Xi i z := by
  have h1 := neg_abs_le z.re
  have h2 := le_abs_self z.re
  unfold Lz
  rw [ite_eq_right (by intro h'; linarith), ite_eq_right (by intro h'; linarith)]

lemma Lz_diff (i : ι) : Differentiable ℂ (F.Lz i) := by
  intro z
  have hθ := P.θ_pos
  have ho1 : IsOpen {z : ℂ | P.θ / 4 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have ho2 : IsOpen {z : ℂ | z.re < -(P.θ / 4)} := isOpen_lt Complex.continuous_re continuous_const
  have ho3 : IsOpen {z : ℂ | |z.re| < P.θ / 2} :=
    isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const
  by_cases c1 : P.θ / 4 < z.re
  · exact (F.E1_diff i c1).congr_of_eventuallyEq
      (eventually_of_mem (ho1.mem_nhds c1) fun w hw => F.Lz_eq_E1 i hw)
  by_cases c2 : z.re < -(P.θ / 4)
  · have hd : DifferentiableAt ℂ (fun w => Γ.ω i * F.E1 (X.bar i) (-w)) z :=
      (DifferentiableAt.comp (g := F.E1 (X.bar i)) z (F.E1_diff _ (by simp; linarith))
        differentiable_neg.differentiableAt).const_mul _
    exact hd.congr_of_eventuallyEq
      (eventually_of_mem (ho2.mem_nhds c2) fun w hw => F.Lz_eq_E2 i hw)
  have c3 : |z.re| < P.θ / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hX := F.Xi_diff i (z := z) (by linarith)
  exact hX.congr_of_eventuallyEq
    (eventually_of_mem (ho3.mem_nhds c3) fun w hw => F.Lz_eq_Xi i hw)

lemma Lz_neg (i : ι) (z : ℂ) : F.Lz i z = Γ.ω i * F.Lz (X.bar i) (-z) := by
  have hθ := P.θ_pos
  have hw := Γ.ω_mul_bar i
  unfold Lz
  simp only [neg_re, X.bar_bar, neg_neg]
  by_cases h1 : P.θ / 2 ≤ z.re
  · rw [ite_eq_left h1, ite_eq_right (by linarith), ite_eq_left (by linarith)]
    linear_combination (F.E1 i z) * hw.symm
  by_cases h2 : z.re ≤ -(P.θ / 2)
  · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left (by linarith)]
  · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (by linarith), ite_eq_right (by linarith), F.Xi_neg i z]

lemma E1_conj (i : ι) {z : ℂ} (hz : -P.θ ≤ z.re) :
    F.E1 (X.bar i) (conj z) = conj (F.E1 i z) := by
  have hθ := P.θ_pos
  unfold E1
  rw [F.B_conj i hz, F.Cc_conj (by linarith) (by linarith) i z, map_mul, ← Complex.exp_conj]

lemma Xi_conj (i : ι) {z : ℂ} (hz : |z.re| ≤ P.θ) :
    F.Xi (X.bar i) (conj z) = conj (F.Xi i z) := by
  have hθ := P.θ_pos
  have h1 : -P.θ ≤ z.re := by have := neg_abs_le z.re; linarith
  have h2 : -P.θ ≤ (-z).re := by have := le_abs_self z.re; simp; linarith
  have h3 := F.B_conj (X.bar i) h2
  rw [X.bar_bar] at h3
  unfold Xi
  have e : -(conj z) = conj (-z) := by simp
  rw [F.B_conj i h1, X.bar_bar, e, h3, Γ.ω_bar, F.Cc_conj (by linarith) le_rfl i z, map_mul,
    map_add, map_mul, ← Complex.exp_conj]

lemma Lz_conj (i : ι) (z : ℂ) : F.Lz (X.bar i) (conj z) = conj (F.Lz i z) := by
  have hθ := P.θ_pos
  unfold Lz
  simp only [conj_re, X.bar_bar]
  by_cases h1 : P.θ / 2 ≤ z.re
  · rw [ite_eq_left h1, ite_eq_left h1, F.E1_conj i (by linarith)]
  by_cases h2 : z.re ≤ -(P.θ / 2)
  · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1, ite_eq_left h2, map_mul, ← Γ.ω_bar]
    have e : -(conj z) = conj (-z) := by simp
    have h3 := F.E1_conj (X.bar i) (z := -z) (by simp; linarith)
    rw [X.bar_bar] at h3
    rw [e, h3]
  · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1, ite_eq_right h2,
      F.Xi_conj i (abs_le.mpr ⟨by linarith, by linarith⟩)]

theorem Lam_entire (i : ι) : Differentiable ℂ (F.Lam i) :=
  (F.Lz_diff i).comp (differentiable_id.sub_const _)

theorem Lam_fe (i : ι) (s : ℂ) : F.Lam i s = Γ.ω i * F.Lam (X.bar i) (1 - s) := by
  unfold Lam
  rw [F.Lz_neg i]
  congr 2
  ring

theorem Lam_conj (i : ι) (s : ℂ) : F.Lam (X.bar i) s = conj (F.Lam i (conj s)) := by
  unfold Lam
  rw [← F.Lz_conj i]
  congr 1
  simp [map_ofNat]

theorem Lam_euler (i : ι) {s : ℂ} (hs : 1 / 2 + P.θ < s.re) :
    F.Lam i s = Γ.G i s * cexp (F.D i (s - 1 / 2) + Γ.Cc F.D P.θ i (s - 1 / 2)) := by
  have hθ := P.θ_pos
  have hz : P.θ < (s - 1 / 2).re := by simp; linarith
  unfold Lam
  rw [F.Lz_eq_E1 i (by linarith), E1, F.Cc_shift_right i (by linarith) (by linarith) hz]
  unfold GammaData.B
  rw [Complex.exp_add]
  simp only [add_sub_cancel]
  ring

lemma Bsum_eq (i : ι) {z : ℂ} (hz : -P.θ ≤ z.re) :
    Γ.B F.D i z + Γ.ω i * Γ.B F.D (X.bar i) (-z) =
      Γ.B F.D i z * (1 + Γ.R F.D i z) := by
  have hB := F.B_ne i hz
  unfold GammaData.R
  field_simp

lemma Xi_eq_mul (i : ι) {z : ℂ} (hz : -P.θ ≤ z.re) :
    F.Xi i z = Γ.B F.D i z * (1 + Γ.R F.D i z) * cexp (Γ.Cc F.D P.θ i z) := by
  unfold Xi; rw [F.Bsum_eq i hz]

lemma Lam_half_add (i : ι) (w : ℂ) : F.Lam i (1 / 2 + w) = F.Lz i w := by
  unfold Lam; congr 1; ring

lemma Lz_ne_zero_pos (i : ι) {z : ℂ} (hz : 0 < z.re) : F.Lz i z ≠ 0 := by
  have hθ := P.θ_pos
  by_cases h : P.θ / 4 < z.re
  · rw [F.Lz_eq_E1 i h]
    exact mul_ne_zero (F.B_ne i (by linarith)) (Complex.exp_ne_zero _)
  · rw [F.Lz_eq_Xi i (abs_lt.mpr ⟨by linarith, by linarith⟩), F.Xi_eq_mul i (by linarith)]
    refine mul_ne_zero (mul_ne_zero (F.B_ne i (by linarith)) ?_) (Complex.exp_ne_zero _)
    intro h1
    have hR := F.norm_R_lt i hz (by linarith)
    have : Γ.R F.D i z = -1 := by linear_combination h1
    rw [this] at hR
    simp at hR

theorem Lam_ne_zero_right (i : ι) {s : ℂ} (hs : 1 / 2 < s.re) : F.Lam i s ≠ 0 :=
  F.Lz_ne_zero_pos i (by simp; linarith)

theorem Lam_ne_zero_left (i : ι) {s : ℂ} (hs : s.re < 1 / 2) : F.Lam i s ≠ 0 := by
  rw [F.Lam_fe i s]
  exact mul_ne_zero (Γ.ω_ne i) (F.Lam_ne_zero_right _ (by simp; linarith))

theorem Lam_zero_re (i : ι) {s : ℂ} (hs : F.Lam i s = 0) : s.re = 1 / 2 := by
  by_contra h
  rcases lt_or_gt_of_ne h with h | h
  · exact F.Lam_ne_zero_left i h hs
  · exact F.Lam_ne_zero_right i h hs

lemma Bneg_hasDerivAt (i : ι) {z : ℂ} (hz : z.re ≤ P.θ) :
    HasDerivAt (fun z => Γ.B F.D (X.bar i) (-z)) (-F.B' (X.bar i) (-z)) z := by
  have h : -P.θ ≤ (-z).re := by simp; linarith
  have hb : DifferentiableAt ℂ (fun z => Γ.B F.D (X.bar i) (-z)) z :=
    DifferentiableAt.comp (g := Γ.B F.D (X.bar i)) z (F.B_diff _ h)
      differentiable_neg.differentiableAt
  have := hb.hasDerivAt
  rw [deriv_comp_neg, (F.B_hasDerivAt (X.bar i) h).deriv] at this
  exact this

lemma P_hasDerivAt (i : ι) {z : ℂ} (hz : |z.re| ≤ P.θ) :
    HasDerivAt (fun z => Γ.B F.D i z + Γ.ω i * Γ.B F.D (X.bar i) (-z))
      (F.B' i z - Γ.ω i * F.B' (X.bar i) (-z)) z := by
  have h1 : -P.θ ≤ z.re := by have := neg_abs_le z.re; linarith
  have h2 : z.re ≤ P.θ := by have := le_abs_self z.re; linarith
  have := (F.B_hasDerivAt i h1).add ((F.Bneg_hasDerivAt i h2).const_mul (Γ.ω i))
  convert this using 1
  ring

theorem Lz_deriv_ne (i : ι) {z : ℂ} (hz0 : z.re = 0) (hzero : F.Lz i z = 0) :
    deriv (F.Lz i) z ≠ 0 := by
  have hθ := P.θ_pos
  have hz : |z.re| < P.θ / 2 := by rw [hz0, abs_zero]; linarith
  have ho : IsOpen {z : ℂ | |z.re| < P.θ / 2} :=
    isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const
  have hev : F.Lz i =ᶠ[𝓝 z] F.Xi i := eventually_of_mem (ho.mem_nhds hz) fun w hw => F.Lz_eq_Xi i hw
  rw [hev.deriv_eq]
  have hC := (F.Cc_diff (c := P.θ) (by linarith) le_rfl i (z := z) (by intro h; linarith)
    (by intro h; linarith)).hasDerivAt
  have hD : HasDerivAt (F.Xi i) _ z :=
    (F.P_hasDerivAt i (z := z) (by rw [hz0, abs_zero]; linarith)).mul hC.cexp
  rw [hD.deriv]
  rw [F.Lz_eq_Xi i hz] at hzero
  unfold Xi at hzero
  have hP : Γ.B F.D i z + Γ.ω i * Γ.B F.D (X.bar i) (-z) = 0 :=
    (mul_eq_zero.mp hzero).resolve_right (Complex.exp_ne_zero _)
  rw [hP, zero_mul, add_zero]
  refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
  intro hP'
  have hB1 := F.B_ne i (z := z) (by linarith)
  have hB2 := F.B_ne (X.bar i) (z := -z) (by simp; linarith)
  have hω := Γ.ω_ne i
  have hl1 := F.logderiv_re i (z := z) (by rw [hz0, abs_zero]; linarith)
  have hl2 := F.logderiv_re (X.bar i) (z := -z) (by simp [hz0]; linarith)
  have e1 : F.B' i z = Γ.ω i * F.B' (X.bar i) (-z) := by linear_combination hP'
  have e2 : Γ.B F.D i z = -(Γ.ω i * Γ.B F.D (X.bar i) (-z)) := by linear_combination hP
  have key : F.B' i z / Γ.B F.D i z + F.B' (X.bar i) (-z) / Γ.B F.D (X.bar i) (-z) = 0 := by
    rw [e1, e2]
    field_simp
    ring
  have := congrArg Complex.re key
  rw [add_re, zero_re] at this
  have := Γ.ℓ_one i z.im
  have := Γ.ℓ_one (X.bar i) (-z).im
  linarith

theorem Lam_deriv_ne (i : ι) {s : ℂ} (hs : F.Lam i s = 0) : deriv (F.Lam i) s ≠ 0 := by
  have hre := F.Lam_zero_re i hs
  have e : F.Lam i = fun s => F.Lz i (s - 1 / 2) := rfl
  rw [e, deriv_comp_sub_const]
  exact F.Lz_deriv_ne i (by simp [hre]) hs

def Rd (i : ι) (w : ℂ) : ℂ :=
  (Γ.ω i * -F.B' (X.bar i) (-w) * Γ.B F.D i w -
    Γ.ω i * Γ.B F.D (X.bar i) (-w) * F.B' i w) / Γ.B F.D i w ^ 2

lemma R_hasDerivAt (i : ι) {w : ℂ} (hw : |w.re| ≤ P.θ) :
    HasDerivAt (Γ.R F.D i) (F.Rd i w) w := by
  have h1 : -P.θ ≤ w.re := by have := neg_abs_le w.re; linarith
  have h2 : w.re ≤ P.θ := by have := le_abs_self w.re; linarith
  exact ((F.Bneg_hasDerivAt i h2).const_mul (Γ.ω i)).div (F.B_hasDerivAt i h1)
    (F.B_ne i h1)

lemma Rd_div (i : ι) {w : ℂ} (hw : |w.re| ≤ P.θ) :
    F.Rd i w / Γ.R F.D i w =
      -(F.B' (X.bar i) (-w) / Γ.B F.D (X.bar i) (-w)) - F.B' i w / Γ.B F.D i w := by
  have h1 : -P.θ ≤ w.re := by have := neg_abs_le w.re; linarith
  have h2 : -P.θ ≤ (-w).re := by have := le_abs_self w.re; simp; linarith
  have hB1 := F.B_ne i h1
  have hB2 := F.B_ne (X.bar i) h2
  have hω := Γ.ω_ne i
  unfold Rd GammaData.R
  field_simp

lemma Rd_div_re (i : ι) (t : ℝ) : (F.Rd i (pt 0 t) / Γ.R F.D i (pt 0 t)).re ≤ -1 := by
  have hθ := P.θ_pos
  rw [F.Rd_div i (by simp; linarith)]
  have hl1 := F.logderiv_re i (z := pt 0 t) (by simp; linarith)
  have hl2 := F.logderiv_re (X.bar i) (z := -pt 0 t) (by simp; linarith)
  have := Γ.ℓ_one i (pt 0 t).im
  have := Γ.ℓ_one (X.bar i) (-pt 0 t).im
  simp only [sub_re, neg_re]
  linarith

lemma path_hasDerivAt (t : ℝ) : HasDerivAt (fun t : ℝ => pt 0 t) I t := by
  have : (fun t : ℝ => pt 0 t) = fun t : ℝ => (0 : ℂ) + (t : ℂ) * I := by
    funext t; simp [pt]
  rw [this]
  simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const I).const_add (0 : ℂ)

lemma arg_hasDerivAt (i : ι) (t : ℝ) (hslit : Γ.R F.D i (pt 0 t) ∈ slitPlane) :
    HasDerivAt (fun t : ℝ => (Γ.R F.D i (pt 0 t)).arg)
      (F.Rd i (pt 0 t) / Γ.R F.D i (pt 0 t)).re t := by
  have hθ := P.θ_pos
  have hg := (F.R_hasDerivAt i (w := pt 0 t) (by simp; linarith)).comp t (path_hasDerivAt t)
  have hl := hg.clog_real hslit
  have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hl
  have e : (fun t : ℝ => (Γ.R F.D i (pt 0 t)).arg) =
      Complex.imCLM ∘ fun t => Complex.log ((Γ.R F.D i ∘ fun t : ℝ => pt 0 t) t) := by
    funext t; simp [Complex.log_im]
  rw [e]
  convert him using 1
  simp only [Complex.imCLM_apply]
  rw [mul_comm, mul_div_assoc, I_mul_im]
  rfl

lemma slit_of (i : ι) (t : ℝ) (h : Γ.R F.D i (pt 0 t) ≠ -1) :
    Γ.R F.D i (pt 0 t) ∈ slitPlane := by
  have hn := F.norm_R_zero i t
  rw [Complex.mem_slitPlane_iff]
  by_contra hc
  push Not at hc
  obtain ⟨hre, him⟩ := hc
  set u := Γ.R F.D i (pt 0 t) with hu
  have hu2 : u = (u.re : ℂ) := by
    apply Complex.ext <;> simp [him]
  rw [hu2, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos hre] at hn
  apply h
  rw [hu2]
  have : u.re = -1 := by linarith
  rw [this]
  push_cast
  ring

theorem exists_zero (i : ι) (M : ℝ) : ∃ t, M ≤ t ∧ Γ.R F.D i (pt 0 t) = -1 := by
  by_contra hc
  push Not at hc
  have hslit : ∀ t, M ≤ t → Γ.R F.D i (pt 0 t) ∈ slitPlane :=
    fun t ht => F.slit_of i t (hc t ht)
  have hd : ∀ t, M ≤ t → HasDerivAt (fun t : ℝ => (Γ.R F.D i (pt 0 t)).arg)
      (F.Rd i (pt 0 t) / Γ.R F.D i (pt 0 t)).re t :=
    fun t ht => F.arg_hasDerivAt i t (hslit t ht)
  obtain ⟨c, hc1, hc2⟩ := exists_hasDerivAt_eq_slope
    (fun t : ℝ => (Γ.R F.D i (pt 0 t)).arg)
    (fun t => (F.Rd i (pt 0 t) / Γ.R F.D i (pt 0 t)).re) (a := M) (b := M + 8) (by linarith)
    (fun t ht => (hd t ht.1).continuousAt.continuousWithinAt)
    (fun t ht => hd t ht.1.le)
  have hle := F.Rd_div_re i c
  rw [hc2] at hle
  have h8 : (M + 8 - M) = 8 := by ring
  rw [h8, div_le_iff₀ (by norm_num)] at hle
  have a1 := Complex.neg_pi_lt_arg (Γ.R F.D i (pt 0 (M + 8)))
  have a2 := Complex.arg_le_pi (Γ.R F.D i (pt 0 M))
  have := Real.pi_le_four
  linarith

theorem Lam_zeros_infinite (i : ι) : {s | F.Lam i s = 0}.Infinite := by
  intro hfin
  obtain ⟨M, hM⟩ := (hfin.image Complex.im).bddAbove
  obtain ⟨t, ht, hR⟩ := F.exists_zero i (M + 1)
  have hθ := P.θ_pos
  have hz : F.Lam i (1 / 2 + pt 0 t) = 0 := by
    rw [F.Lam_half_add, F.Lz_eq_Xi i (by simp; linarith), F.Xi_eq_mul i (by simp; linarith), hR]
    ring
  have := hM ⟨_, hz, rfl⟩
  simp at this
  linarith

lemma Cint_norm_le (i : ι) {c d : ℝ} (hc : P.θ / 8 ≤ c) (hcθ : c ≤ P.θ) (hd : 0 < d)
    (hd1 : d ≤ 1) {z : ℂ} (h1 : d ≤ |z.re - c|) (h2 : d ≤ |z.re + c|) (t : ℝ) :
    ‖Γ.Cint F.D c i z t‖ ≤ 2 / (Real.pi * d) * (2 * (2 + |t|) ^ (-2 : ℝ) +
      (1 + |z.im - t|) ^ (-qE c) + (1 + |z.im + t|) ^ (-qE c)) := by
  have hθ := P.θ_pos
  have hθ' := P.θ_lt
  have hpi := Real.pi_pos
  have hc0 : 0 < c := by linarith
  have hf1 := F.norm_f_le i hc hcθ t
  have hf2 := F.norm_f_le (X.bar i) hc hcθ t
  have hi1 := inv_norm_le (v := z - pt c t) hd hd1 (by simpa using h1)
  have hi2 := inv_norm_le (v := z + pt c t) hd hd1 (by simpa using h2)
  simp only [sub_im, add_im, pt_im] at hi1 hi2
  have y1 := young_pt hc0 (by linarith) t (z.im - t)
  have y2 := young_pt hc0 (by linarith) t (z.im + t)
  unfold GammaData.Cint
  rw [norm_mul, norm_inv]
  have hn : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
    rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  rw [hn]
  have hs := norm_sub_le (Γ.f F.D i (pt c t) / (z - pt c t))
    (Γ.f F.D (X.bar i) (pt c t) / (z + pt c t))
  rw [norm_div, norm_div, div_eq_mul_inv, div_eq_mul_inv] at hs
  have hr : 0 ≤ (2 + |t|) ^ (-c) := Real.rpow_nonneg (by positivity) _
  have k1 : ‖Γ.f F.D i (pt c t)‖ * ‖z - pt c t‖⁻¹ ≤
      2 * (2 + |t|) ^ (-c) * (2 / d * (1 + |z.im - t|)⁻¹) :=
    mul_le_mul hf1 hi1 (by positivity) (by positivity)
  have k2 : ‖Γ.f F.D (X.bar i) (pt c t)‖ * ‖z + pt c t‖⁻¹ ≤
      2 * (2 + |t|) ^ (-c) * (2 / d * (1 + |z.im + t|)⁻¹) :=
    mul_le_mul hf2 hi2 (by positivity) (by positivity)
  have hsum : ‖Γ.f F.D i (pt c t) / (z - pt c t) - Γ.f F.D (X.bar i) (pt c t) / (z + pt c t)‖
      ≤ 4 / d * ((2 + |t|) ^ (-2 : ℝ) + (1 + |z.im - t|) ^ (-qE c) +
        ((2 + |t|) ^ (-2 : ℝ) + (1 + |z.im + t|) ^ (-qE c))) := by
    have hd' : 0 ≤ 4 / d := by positivity
    calc _ ≤ _ := hs
      _ ≤ 2 * (2 + |t|) ^ (-c) * (2 / d * (1 + |z.im - t|)⁻¹) +
          2 * (2 + |t|) ^ (-c) * (2 / d * (1 + |z.im + t|)⁻¹) := add_le_add k1 k2
      _ = 4 / d * ((2 + |t|) ^ (-c) * (1 + |z.im - t|)⁻¹ +
          (2 + |t|) ^ (-c) * (1 + |z.im + t|)⁻¹) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add y1 y2) hd'
  calc (2 * Real.pi)⁻¹ * ‖_‖ ≤ (2 * Real.pi)⁻¹ * (4 / d * ((2 + |t|) ^ (-2 : ℝ) +
        (1 + |z.im - t|) ^ (-qE c) + ((2 + |t|) ^ (-2 : ℝ) + (1 + |z.im + t|) ^ (-qE c)))) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by field_simp; ring

lemma Cc_norm_le (i : ι) {c d : ℝ} (hc : P.θ / 8 ≤ c) (hcθ : c ≤ P.θ) (hd : 0 < d)
    (hd1 : d ≤ 1) {z : ℂ} (h1 : d ≤ |z.re - c|) (h2 : d ≤ |z.re + c|) :
    ‖Γ.Cc F.D c i z‖ ≤ Cb c d := by
  have hθ := P.θ_pos
  have hθ' := P.θ_lt
  have hc0 : 0 < c := by linarith
  have hq : 1 < qE c := (qE_conj hc0 (by linarith)).symm.lt
  have i0 := (integrable_two_add_rpow (σ := 2) (by norm_num)).const_mul 2
  have i1 := (integrable_one_add_rpow hq).comp_sub_left z.im
  have i2 := (integrable_one_add_rpow hq).comp_add_left z.im
  have hint := ((i0.add i1).add i2).const_mul (2 / (Real.pi * d))
  unfold GammaData.Cc
  refine (norm_integral_le_of_norm_le hint
    (Eventually.of_forall fun t => F.Cint_norm_le i hc hcθ hd hd1 h1 h2 t)).trans (le_of_eq ?_)
  have i01 : Integrable (fun t : ℝ => 2 * (2 + |t|) ^ (-2 : ℝ) + (1 + |z.im - t|) ^ (-qE c)) :=
    i0.add i1
  rw [integral_const_mul]
  simp only [Pi.add_apply]
  rw [integral_add i01 i2, integral_add i0 i1, integral_const_mul]
  have e1 := integral_sub_left_eq_self (fun u : ℝ => (1 + |u|) ^ (-qE c)) volume z.im
  have e2 := integral_add_left_eq_self (μ := volume) (fun u : ℝ => (1 + |u|) ^ (-qE c)) z.im
  rw [e1, e2]
  unfold Cb K2 Kq
  ring

lemma norm_B_le (i : ι) {z : ℂ} (hz : F.lo ≤ z.re) :
    ‖Γ.B F.D i z‖ ≤ ‖Γ.G i (1 / 2 + z)‖ * Real.exp (P.r * Γ.ℓ i z.im) := by
  unfold GammaData.B
  rw [norm_mul, Complex.norm_exp]
  have := (Complex.re_le_norm (F.D i z)).trans (F.D_le i hz)
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr this) (norm_nonneg _)

lemma norm_Bneg_le (i : ι) {z : ℂ} (hz : z.re ≤ P.θ) :
    ‖Γ.B F.D (X.bar i) (-z)‖ ≤
      ‖Γ.G i (1 / 2 - conj z)‖ * Real.exp (P.r * Γ.ℓ i z.im) := by
  have hlo : F.lo ≤ (-z).re := by
    have := F.lo_lt_θ; simp; linarith
  refine (F.norm_B_le (X.bar i) hlo).trans (le_of_eq ?_)
  have hre : 1 / 2 - P.θ ≤ (1 / 2 + -z).re := by simp; linarith
  rw [Γ.G_bar i _ hre, norm_conj, neg_im, Γ.ℓ_bar, Γ.ℓ_even]
  congr 3
  rw [map_add, map_neg]
  simp [map_ofNat]
  ring

lemma Lz_eq_Xi' (i : ι) {z : ℂ} (hz : |z.re| ≤ P.θ / 2) : F.Lz i z = F.Xi i z := by
  have hθ := P.θ_pos
  have h1 := neg_abs_le z.re
  have h2 := le_abs_self z.re
  by_cases c1 : P.θ / 4 < z.re
  · rw [F.Lz_eq_E1 i c1, F.Xi_eq_E1 i c1 (by linarith)]
  by_cases c2 : z.re < -(P.θ / 4)
  · rw [F.Lz_eq_E2 i c2, F.Xi_neg i z, F.Xi_eq_E1 _ (by simp; linarith) (by simp; linarith)]
  exact F.Lz_eq_Xi i (abs_lt.mpr ⟨by linarith, by linarith⟩)

theorem Lam_bound_strip (i : ι) {z : ℂ} (hz : |z.re| ≤ P.θ / 2) :
    ‖F.Lam i (1 / 2 + z)‖ ≤ Real.exp (Cth P.θ + P.r * Γ.ℓ i z.im) *
      (‖Γ.G i (1 / 2 + z)‖ + ‖Γ.G i (1 / 2 - conj z)‖) := by
  have hθ := P.θ_pos
  have hθ' := P.θ_lt
  have h1 := neg_abs_le z.re
  have h2 := le_abs_self z.re
  rw [F.Lam_half_add, F.Lz_eq_Xi' i hz]
  unfold Xi
  rw [norm_mul, Complex.norm_exp]
  have hC := F.Cc_norm_le i (c := P.θ) (d := P.θ / 2) (z := z) (by linarith) le_rfl
    (by linarith) (by linarith) (by rw [abs_of_nonpos (by linarith)]; linarith)
    (by rw [abs_of_nonneg (by linarith)]; linarith)
  have hC' : (Γ.Cc F.D P.θ i z).re ≤ Cth P.θ := by
    have := Cb_nonneg (P.θ / 4) (d := P.θ / 4) (by linarith)
    unfold Cth
    linarith [Complex.re_le_norm (Γ.Cc F.D P.θ i z)]
  have hlo : F.lo ≤ z.re := by have := F.lo_lt_θ; linarith
  have hB1 := F.norm_B_le i hlo
  have hB2 := F.norm_Bneg_le i (z := z) (by linarith)
  have hω := Γ.ω_norm i
  have hsum : ‖Γ.B F.D i z + Γ.ω i * Γ.B F.D (X.bar i) (-z)‖ ≤
      (‖Γ.G i (1 / 2 + z)‖ + ‖Γ.G i (1 / 2 - conj z)‖) * Real.exp (P.r * Γ.ℓ i z.im) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, hω, one_mul, add_mul]
    exact add_le_add hB1 hB2
  rw [Real.exp_add]
  calc _ ≤ (‖Γ.G i (1 / 2 + z)‖ + ‖Γ.G i (1 / 2 - conj z)‖) *
        Real.exp (P.r * Γ.ℓ i z.im) * Real.exp (Cth P.θ) :=
        mul_le_mul hsum (Real.exp_le_exp.mpr hC') (by positivity) (by positivity)
    _ = _ := by ring

theorem Lam_bound_right (i : ι) {z : ℂ} (hz : P.θ / 2 ≤ z.re) :
    ‖F.Lam i (1 / 2 + z)‖ ≤ Real.exp (Cth P.θ + P.r * Γ.ℓ i z.im) *
      ‖Γ.G i (1 / 2 + z)‖ := by
  have hθ := P.θ_pos
  have hθ' := P.θ_lt
  rw [F.Lam_half_add, F.Lz_eq_E1 i (by linarith)]
  unfold E1
  rw [norm_mul, Complex.norm_exp]
  have hC := F.Cc_norm_le i (c := P.θ / 4) (d := P.θ / 4) (z := z) (by linarith)
    (by linarith) (by linarith) (by linarith) (by rw [abs_of_nonneg (by linarith)]; linarith)
    (by rw [abs_of_nonneg (by linarith)]; linarith)
  have hC' : (Γ.Cc F.D (P.θ / 4) i z).re ≤ Cth P.θ := by
    have := Cb_nonneg P.θ (d := P.θ / 2) (by linarith)
    unfold Cth
    linarith [Complex.re_le_norm (Γ.Cc F.D (P.θ / 4) i z)]
  have hlo : F.lo ≤ z.re := by have := F.lo_lt_θ; linarith
  have hB1 := F.norm_B_le i hlo
  rw [Real.exp_add]
  calc _ ≤ ‖Γ.G i (1 / 2 + z)‖ * Real.exp (P.r * Γ.ℓ i z.im) * Real.exp (Cth P.θ) :=
        mul_le_mul hB1 (Real.exp_le_exp.mpr hC') (by positivity) (by positivity)
    _ = _ := by ring

end Sol

end Selberg.Reflection
