module

public import SelbergDefinitions.Reflection.Sol
public import SelbergOrthogonality.Reflection.Symmetry
public import SelbergOrthogonality.Reflection.Contour
public import SelbergOrthogonality.Reflection.Line

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Set Topology Metric
open scoped ComplexConjugate

namespace Selberg.Reflection

lemma hasDerivAt_log_norm {F : ℝ → ℂ} {F' : ℂ} {x : ℝ} (hF : HasDerivAt F F' x)
    (hne : F x ≠ 0) : HasDerivAt (fun y => Real.log ‖F y‖) (F' / F x).re x := by
  have h1 := hF.norm_sq
  have h2 : 0 < ‖F x‖ ^ 2 := by positivity
  have h3 := (h1.log h2.ne').const_mul (1 / 2 : ℝ)
  have e : (fun y => Real.log ‖F y‖) = fun y => 1 / 2 * Real.log (‖F y‖ ^ 2) := by
    funext y; rw [Real.log_pow]; push_cast; ring
  rw [e]
  convert h3 using 1
  rw [Complex.inner, Complex.div_re, Complex.sq_norm]
  have hn : Complex.normSq (F x) ≠ 0 := (Complex.normSq_pos.mpr hne).ne'
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  field_simp
  ring

lemma qE_conj {c : ℝ} (hc0 : 0 < c) (hc1 : c < 2) : (2 / c).HolderConjugate (qE c) :=
  Real.HolderConjugate.conjExponent (by rw [lt_div_iff₀ hc0]; linarith)

lemma integrable_one_add_rpow {q : ℝ} (hq : 1 < q) :
    Integrable (fun u : ℝ => (1 + |u|) ^ (-q)) := by
  simpa [Real.norm_eq_abs] using
    integrable_one_add_norm (E := ℝ) (μ := volume) (r := q) (by simpa using hq)

lemma K2_nonneg : 0 ≤ K2 := integral_nonneg fun _ => Real.rpow_nonneg (by positivity) _

lemma Kq_nonneg (c : ℝ) : 0 ≤ Kq c := integral_nonneg fun _ => Real.rpow_nonneg (by positivity) _

lemma Cb_nonneg (c : ℝ) {d : ℝ} (hd : 0 < d) : 0 ≤ Cb c d := by
  unfold Cb
  have := K2_nonneg
  have := Kq_nonneg c
  have := Real.pi_pos
  positivity

lemma young_pt {c : ℝ} (hc0 : 0 < c) (hc1 : c < 2) (t u : ℝ) :
    (2 + |t|) ^ (-c) * (1 + |u|)⁻¹ ≤ (2 + |t|) ^ (-2 : ℝ) + (1 + |u|) ^ (-qE c) := by
  have h := qE_conj hc0 hc1
  have hy := Real.young_inequality_of_nonneg (a := (2 + |t|) ^ (-c)) (b := (1 + |u|)⁻¹)
    (Real.rpow_nonneg (by positivity) _) (by positivity) h
  have e1 : ((2 + |t|) ^ (-c)) ^ (2 / c) = (2 + |t|) ^ (-2 : ℝ) := by
    rw [← Real.rpow_mul (by positivity)]; congr 1; field_simp
  have e2 : ((1 + |u|)⁻¹) ^ (qE c) = (1 + |u|) ^ (-qE c) := by
    rw [Real.inv_rpow (by positivity), Real.rpow_neg (by positivity)]
  rw [e1, e2] at hy
  have hp : 1 ≤ 2 / c := h.lt.le
  have hq : 1 ≤ qE c := h.symm.lt.le
  have a1 : (2 + |t|) ^ (-2 : ℝ) / (2 / c) ≤ (2 + |t|) ^ (-2 : ℝ) :=
    div_le_self (Real.rpow_nonneg (by positivity) _) hp
  have a2 : (1 + |u|) ^ (-qE c) / qE c ≤ (1 + |u|) ^ (-qE c) :=
    div_le_self (Real.rpow_nonneg (by positivity) _) hq
  linarith

lemma inv_norm_le {v : ℂ} {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (h : d ≤ |v.re|) :
    ‖v‖⁻¹ ≤ 2 / d * (1 + |v.im|)⁻¹ := by
  have h1 : |v.re| ≤ ‖v‖ := Complex.abs_re_le_norm v
  have h2 : |v.im| ≤ ‖v‖ := Complex.abs_im_le_norm v
  have h3 : d * (1 + |v.im|) ≤ 2 * ‖v‖ := by
    have := abs_nonneg v.im
    nlinarith
  have e : 2 / d * (1 + |v.im|)⁻¹ = (d * (1 + |v.im|) / 2)⁻¹ := by
    field_simp
  rw [e]
  exact inv_anti₀ (by positivity) (by linarith)

namespace GammaData

variable {ι : Type*} {P : Params} {X : Chars ι} (Γ : GammaData P X)

lemma Cc_neg (D : ι → ℂ → ℂ) (c : ℝ) (i : ι) (z : ℂ) :
    Γ.Cc D c (X.bar i) (-z) = Γ.Cc D c i z := by
  unfold Cc Cint
  congr 1
  funext t
  rw [X.bar_bar]
  have e1 : -z - pt c t = -(z + pt c t) := by ring
  have e2 : -z + pt c t = -(z - pt c t) := by ring
  rw [e1, e2, div_neg, div_neg]
  ring

lemma ω_mul_bar (i : ι) : Γ.ω i * Γ.ω (X.bar i) = 1 := by
  rw [Γ.ω_bar, Complex.mul_conj, Complex.normSq_eq_norm_sq, Γ.ω_norm]
  simp

lemma ω_ne (i : ι) : Γ.ω i ≠ 0 := by
  intro h; have := Γ.ω_norm i; rw [h, norm_zero] at this; norm_num at this

end GammaData

namespace Sol

variable {ι : Type*} {P : Params} {X : Chars ι} {Γ : GammaData P X} (F : Sol Γ)

lemma D_hasDerivAt (i : ι) {z : ℂ} (hz : F.lo < z.re) :
    HasDerivAt (F.D i) (deriv (F.D i) z) z :=
  ((F.D_diff i).differentiableAt
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz)).hasDerivAt

lemma lo_lt {z : ℂ} (hz : -P.θ ≤ z.re) : F.lo < z.re := by
  linarith [F.lo_lt_θ]

lemma G_half_re {z : ℂ} (hz : -P.θ ≤ z.re) : 1 / 2 - P.θ ≤ (1 / 2 + z).re := by
  simp; linarith

lemma B_ne (i : ι) {z : ℂ} (hz : -P.θ ≤ z.re) : Γ.B F.D i z ≠ 0 :=
  mul_ne_zero (Γ.G_ne i _ (G_half_re hz)) (Complex.exp_ne_zero _)

def B' (i : ι) (z : ℂ) : ℂ :=
  deriv (Γ.G i) (1 / 2 + z) * cexp (F.D i z) + Γ.G i (1 / 2 + z) *
    (cexp (F.D i z) * deriv (F.D i) z)

lemma B_hasDerivAt (i : ι) {z : ℂ} (hz : -P.θ ≤ z.re) :
    HasDerivAt (Γ.B F.D i) (F.B' i z) z := by
  have hG := (Γ.G_an i _ (G_half_re hz)).differentiableAt.hasDerivAt
  have hG' : HasDerivAt (fun z => Γ.G i (1 / 2 + z)) (deriv (Γ.G i) (1 / 2 + z)) z := by
    have := hG.comp z ((hasDerivAt_id z).const_add (1 / 2))
    simp only [mul_one] at this
    exact this
  have hD := (F.D_hasDerivAt i (F.lo_lt hz)).cexp
  unfold GammaData.B B'
  exact hG'.mul hD

lemma logderiv_eq (i : ι) {z : ℂ} (hz : -P.θ ≤ z.re) :
    F.B' i z / Γ.B F.D i z =
      deriv (Γ.G i) (1 / 2 + z) / Γ.G i (1 / 2 + z) + deriv (F.D i) z := by
  have hG := Γ.G_ne i _ (G_half_re hz)
  have hE := Complex.exp_ne_zero (F.D i z)
  unfold B' GammaData.B
  set g := Γ.G i (1 / 2 + z)
  set g' := deriv (Γ.G i) (1 / 2 + z)
  set e := cexp (F.D i z)
  rw [div_eq_iff (mul_ne_zero hG hE)]
  field_simp

lemma logderiv_re (i : ι) {z : ℂ} (hz : |z.re| ≤ P.θ) :
    Γ.ℓ i z.im / 2 ≤ (F.B' i z / Γ.B F.D i z).re := by
  have hz' : -P.θ ≤ z.re := by have := neg_abs_le z.re; linarith
  rw [F.logderiv_eq i hz', Complex.add_re]
  have h1 := Γ.G3 i z.re z.im hz
  rw [← eq_pt z] at h1
  have h2 := F.D'_le i hz'
  have h3 : -‖deriv (F.D i) z‖ ≤ (deriv (F.D i) z).re := by
    have := Complex.abs_re_le_norm (deriv (F.D i) z)
    have := neg_abs_le (deriv (F.D i) z).re
    linarith
  linarith

lemma B_conj (i : ι) {w : ℂ} (hw : -P.θ ≤ w.re) :
    Γ.B F.D (X.bar i) (conj w) = conj (Γ.B F.D i w) := by
  have hw' : F.lo ≤ w.re := by
    have := F.lo_lt_θ
    linarith
  unfold GammaData.B
  rw [F.D_conj i hw', map_mul, ← Complex.exp_conj, Γ.G_bar i _ (by simp; linarith)]
  congr 2
  rw [map_add, Complex.conj_conj]
  simp [map_ofNat]

lemma norm_R_eq (i : ι) (x t : ℝ) (hx : |x| ≤ P.θ) :
    ‖Γ.R F.D i (pt x t)‖ = ‖Γ.B F.D i (pt (-x) t)‖ / ‖Γ.B F.D i (pt x t)‖ := by
  have hx' : -P.θ ≤ -x := by have := le_abs_self x; linarith
  unfold GammaData.R
  rw [norm_div, norm_mul, Γ.ω_norm, one_mul, neg_pt, ← conj_pt,
    F.B_conj i (by simpa using hx'), norm_conj]

lemma log_norm_B_mono (i : ι) (t : ℝ) :
    MonotoneOn (fun v => Real.log ‖Γ.B F.D i (pt v t)‖ - Γ.ℓ i t / 2 * v)
      (Icc (-P.θ) P.θ) := by
  have hpath : ∀ v : ℝ, HasDerivAt (fun v : ℝ => pt v t) 1 v := by
    intro v
    have : (fun v : ℝ => pt v t) = fun v : ℝ => (v : ℂ) + t * I := by funext v; rfl
    rw [this]
    simpa using (Complex.ofRealCLM.hasDerivAt (x := v)).add_const ((t : ℂ) * I)
  have hB : ∀ v ∈ Icc (-P.θ) P.θ, HasDerivAt (fun v : ℝ => Γ.B F.D i (pt v t))
      (F.B' i (pt v t)) v := by
    intro v hv
    have := (F.B_hasDerivAt i (z := pt v t) (by simpa using hv.1)).comp v (hpath v)
    simp only [mul_one] at this
    exact this
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    (f' := fun v => (F.B' i (pt v t) / Γ.B F.D i (pt v t)).re - Γ.ℓ i t / 2)
  · intro v hv
    apply ContinuousAt.continuousWithinAt
    have hne := F.B_ne i (z := pt v t) (by simpa using hv.1)
    refine ContinuousAt.sub ?_ (continuousAt_const.mul continuousAt_id)
    exact ((hB v hv).continuousAt.norm).log (norm_ne_zero_iff.mpr hne)
  · intro v hv
    rw [interior_Icc] at hv
    have hv' := Ioo_subset_Icc_self hv
    have hne := F.B_ne i (z := pt v t) (by simpa using hv'.1)
    have := (hasDerivAt_log_norm (hB v hv') hne).sub
      ((hasDerivAt_id v).const_mul (Γ.ℓ i t / 2))
    simp only [mul_one] at this
    exact this.hasDerivWithinAt
  · intro v hv
    rw [interior_Icc] at hv
    have := F.logderiv_re i (z := pt v t) (by
      simp only [pt_re]; exact abs_le.mpr ⟨hv.1.le, hv.2.le⟩)
    simp only [pt_im] at this
    linarith

lemma norm_R_le (i : ι) {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ P.θ) (t : ℝ) :
    ‖Γ.R F.D i (pt x t)‖ ≤ Real.exp (-(x * Γ.ℓ i t)) := by
  have hθ := P.θ_pos
  have hm := F.log_norm_B_mono i t (a := -x) (b := x) ⟨by linarith, by linarith⟩
    ⟨by linarith, hx⟩ (by linarith)
  simp only at hm
  have hx' : |x| ≤ P.θ := by rw [abs_of_nonneg hx0]; exact hx
  rw [F.norm_R_eq i x t hx']
  have h1 := F.B_ne i (z := pt x t) (by simp; linarith)
  have h2 := F.B_ne i (z := pt (-x) t) (by simp; linarith)
  have hp1 := norm_pos_iff.mpr h1
  have hp2 := norm_pos_iff.mpr h2
  rw [div_le_iff₀ hp1]
  have : Real.log ‖Γ.B F.D i (pt (-x) t)‖ ≤ Real.log ‖Γ.B F.D i (pt x t)‖ - x * Γ.ℓ i t := by
    linarith
  calc ‖Γ.B F.D i (pt (-x) t)‖ = Real.exp (Real.log ‖Γ.B F.D i (pt (-x) t)‖) :=
        (Real.exp_log hp2).symm
    _ ≤ Real.exp (Real.log ‖Γ.B F.D i (pt x t)‖ - x * Γ.ℓ i t) := Real.exp_le_exp.mpr this
    _ = Real.exp (-(x * Γ.ℓ i t)) * ‖Γ.B F.D i (pt x t)‖ := by
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hp1, mul_comm]

lemma norm_R_zero (i : ι) (t : ℝ) : ‖Γ.R F.D i (pt 0 t)‖ = 1 := by
  have hθ := P.θ_pos
  rw [F.norm_R_eq i 0 t (by simp; linarith), neg_zero]
  have := F.B_ne i (z := pt 0 t) (by simp; linarith)
  exact div_self (norm_ne_zero_iff.mpr this)

lemma B_diff (i : ι) {w : ℂ} (hw : -P.θ ≤ w.re) : DifferentiableAt ℂ (Γ.B F.D i) w :=
  (F.B_hasDerivAt i hw).differentiableAt

lemma R_diff (i : ι) {w : ℂ} (hw : |w.re| ≤ P.θ) : DifferentiableAt ℂ (Γ.R F.D i) w := by
  have h1 : -P.θ ≤ w.re := by have := neg_abs_le w.re; linarith
  have h2 : -P.θ ≤ (-w).re := by have := le_abs_self w.re; simp; linarith
  have hb : DifferentiableAt ℂ (fun z => Γ.B F.D (X.bar i) (-z)) w :=
    DifferentiableAt.comp (g := Γ.B F.D (X.bar i)) w (F.B_diff _ h2)
      differentiable_neg.differentiableAt
  show DifferentiableAt ℂ (fun z => Γ.ω i * Γ.B F.D (X.bar i) (-z) / Γ.B F.D i z) w
  exact (hb.const_mul _).div (F.B_diff i h1) (F.B_ne i h1)

lemma norm_R_lt (i : ι) {w : ℂ} (hw0 : 0 < w.re) (hw : w.re ≤ P.θ) : ‖Γ.R F.D i w‖ < 1 := by
  rw [eq_pt w]
  refine (F.norm_R_le i hw0.le hw w.im).trans_lt ?_
  rw [← Real.exp_zero, Real.exp_lt_exp, neg_lt_zero]
  exact mul_pos hw0 (Γ.ℓ_pos i _)

lemma f_diff (i : ι) {w : ℂ} (hw0 : 0 < w.re) (hw : w.re ≤ P.θ) :
    DifferentiableAt ℂ (Γ.f F.D i) w := by
  have hR := F.R_diff i (w := w) (by rw [abs_of_pos hw0]; exact hw)
  show DifferentiableAt ℂ (fun z => Complex.log (1 + Γ.R F.D i z)) w
  exact ((differentiableAt_const _).add hR).clog
    (mem_slitPlane_of_norm_lt_one (F.norm_R_lt i hw0 hw))

lemma norm_R_le_rpow (i : ι) {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ P.θ) (t : ℝ) :
    ‖Γ.R F.D i (pt x t)‖ ≤ (2 + |t|) ^ (-x) := by
  refine (F.norm_R_le i hx0 hx t).trans ?_
  have h2 : 0 < 2 + |t| := by positivity
  rw [Real.rpow_def_of_pos h2, Real.exp_le_exp]
  have hl := Γ.ℓ_log i t
  have hq := X.q_ge i
  have hlog : Real.log (2 + |t|) ≤ Γ.ℓ i t := by
    refine le_trans ?_ hl
    rw [Real.log_mul (by linarith) h2.ne']
    linarith [Real.log_nonneg hq]
  nlinarith

lemma norm_R_le_half (i : ι) {x : ℝ} (hx0 : P.θ / 8 ≤ x) (hx : x ≤ P.θ) (t : ℝ) :
    ‖Γ.R F.D i (pt x t)‖ ≤ 1 / 2 := by
  have hθ := P.θ_pos
  refine (F.norm_R_le i (by linarith) hx t).trans ?_
  have hl := F.ℓ_big i t
  have h : Real.log 2 ≤ x * Γ.ℓ i t := by
    have h1 : P.θ / 8 * (8 * Real.log 2 / P.θ) = Real.log 2 := by field_simp
    have h2 : 0 ≤ 8 * Real.log 2 / P.θ := by positivity
    calc Real.log 2 = P.θ / 8 * (8 * Real.log 2 / P.θ) := h1.symm
      _ ≤ x * Γ.ℓ i t := mul_le_mul hx0 hl h2 (by linarith)
  calc Real.exp (-(x * Γ.ℓ i t)) ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr (by linarith)
    _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num

lemma norm_f_le (i : ι) {x : ℝ} (hx0 : P.θ / 8 ≤ x) (hx : x ≤ P.θ) (t : ℝ) :
    ‖Γ.f F.D i (pt x t)‖ ≤ 2 * (2 + |t|) ^ (-x) := by
  have hθ := P.θ_pos
  have h1 := F.norm_R_le_half i hx0 hx t
  have h2 := F.norm_R_le_rpow i (by linarith) hx t
  unfold GammaData.f
  refine (norm_log_one_add_half_le_self h1).trans ?_
  nlinarith [norm_nonneg (Γ.R F.D i (pt x t))]

lemma f_line (i : ι) {c : ℝ} (hc : P.θ / 8 ≤ c) (hcθ : c ≤ P.θ) :
    LineFn (fun t => Γ.f F.D i (pt c t)) 2 c := by
  have hθ := P.θ_pos
  refine ⟨?_, by norm_num, by linarith, F.norm_f_le i hc hcθ⟩
  rw [continuous_iff_continuousAt]
  intro t
  have hp : Continuous (fun t : ℝ => pt c t) := by unfold pt; fun_prop
  exact (F.f_diff i (w := pt c t) (by simp; linarith) (by simp; linarith)).continuousAt.comp
    hp.continuousAt

lemma decay (i : ι) {a b : ℝ} (ha : P.θ / 8 ≤ a) (hb : b ≤ P.θ) {den : ℂ → ℂ} {y : ℝ}
    (hden : ∀ x t, |y| + 1 ≤ |t| → 1 ≤ ‖den (pt x t)‖) :
    Decay (fun w => Γ.f F.D i w / den w) a b := by
  have hθ := P.θ_pos
  intro ε hε
  have ht : Tendsto (fun T : ℝ => 2 * (2 + T) ^ (-a)) atTop (𝓝 (2 * 0)) :=
    ((tendsto_rpow_neg_atTop (by linarith)).comp (tendsto_atTop_add_const_left _ 2 tendsto_id)).const_mul 2
  rw [mul_zero] at ht
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp ((tendsto_order.1 ht).2 ε hε)
  refine ⟨max T₁ (|y| + 1), fun x t hax hxb ht => ?_⟩
  have hd := hden x t (le_of_max_le_right ht)
  have hf := F.norm_f_le i (x := x) (by linarith) (hxb.trans hb) t
  have h2 : 1 ≤ 2 + |t| := by linarith [abs_nonneg t]
  have hmono : (2 + |t|) ^ (-x) ≤ (2 + |t|) ^ (-a) :=
    Real.rpow_le_rpow_of_exponent_le h2 (by linarith)
  have hT := hT₁ |t| (le_of_max_le_left ht)
  rw [norm_div, div_le_iff₀ (by linarith)]
  nlinarith [norm_nonneg (Γ.f F.D i (pt x t))]

lemma den_sub (z : ℂ) (x t : ℝ) (h : |z.im| + 1 ≤ |t|) : 1 ≤ ‖z - pt x t‖ := by
  refine le_trans ?_ (Complex.abs_im_le_norm _)
  simp only [sub_im, pt_im]
  have := abs_sub_abs_le_abs_sub t z.im
  rw [abs_sub_comm] at this
  linarith

lemma den_add (z : ℂ) (x t : ℝ) (h : |z.im| + 1 ≤ |t|) : 1 ≤ ‖z + pt x t‖ := by
  refine le_trans ?_ (Complex.abs_im_le_norm _)
  simp only [add_im, pt_im]
  have := abs_sub_abs_le_abs_sub t (-z.im)
  rw [abs_neg, sub_neg_eq_add, add_comm] at this
  linarith

lemma Cc_eq (i : ι) {c : ℝ} {z : ℂ}
    (h1 : Integrable (fun t => Γ.f F.D i (pt c t) / (z - pt c t)))
    (h2 : Integrable (fun t => Γ.f F.D (X.bar i) (pt c t) / (z + pt c t))) :
    Γ.Cc F.D c i z = (2 * Real.pi : ℂ)⁻¹ * ((∫ t, Γ.f F.D i (pt c t) / (z - pt c t)) -
      ∫ t, Γ.f F.D (X.bar i) (pt c t) / (z + pt c t)) := by
  unfold GammaData.Cc GammaData.Cint
  rw [integral_const_mul, integral_sub h1 h2]

theorem Cc_shift_mid (i : ι) {c : ℝ} (hc : P.θ / 8 ≤ c) {z : ℂ} (hcz : c < z.re)
    (hzθ : z.re < P.θ) :
    Γ.Cc F.D c i z = Γ.Cc F.D P.θ i z + Γ.f F.D i z := by
  have hθ := P.θ_pos
  have hcθ : c ≤ P.θ := by linarith
  have L1c := F.f_line i hc hcθ
  have L1θ := F.f_line i (c := P.θ) (by linarith) le_rfl
  have L2c := F.f_line (X.bar i) hc hcθ
  have L2θ := F.f_line (X.bar i) (c := P.θ) (by linarith) le_rfl
  have i1c := L1c.integrable_div (z := z) (c := c) (by intro h; linarith)
  have i1θ := L1θ.integrable_div (z := z) (c := P.θ) (by intro h; linarith)
  have i2c := L2c.integrable_div_add (z := z) (c := c) (by intro h; linarith)
  have i2θ := L2θ.integrable_div_add (z := z) (c := P.θ) (by intro h; linarith)
  rw [F.Cc_eq i i1c i2c, F.Cc_eq i i1θ i2θ]
  have hp := shift_pole (h := Γ.f F.D i) (a := c) (b := P.θ) hcz hzθ
    (fun w h1 h2 => F.f_diff i (by linarith) h2)
    (F.decay i hc le_rfl (den_sub z)) i1c i1θ
  have hn := shift_noPole (g := fun w => Γ.f F.D (X.bar i) w / (z + w)) hcθ
    (fun w h1 h2 => by
      refine (F.f_diff _ (by linarith) h2).div (differentiableAt_const _ |>.add differentiableAt_id) ?_
      intro h
      have := congrArg Complex.re h
      simp at this
      linarith)
    (F.decay (X.bar i) hc le_rfl (den_add z)) i2c i2θ
  rw [hn]
  have : (∫ t, Γ.f F.D i (pt c t) / (z - pt c t)) =
      (∫ t, Γ.f F.D i (pt P.θ t) / (z - pt P.θ t)) + (2 * Real.pi : ℂ) * Γ.f F.D i z := by
    linear_combination -hp
  rw [this]
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  field_simp
  ring

theorem Cc_shift_right (i : ι) {c : ℝ} (hc : P.θ / 8 ≤ c) (hcθ : c ≤ P.θ) {z : ℂ}
    (hz : P.θ < z.re) : Γ.Cc F.D c i z = Γ.Cc F.D P.θ i z := by
  have hθ := P.θ_pos
  have L1c := F.f_line i hc hcθ
  have L1θ := F.f_line i (c := P.θ) (by linarith) le_rfl
  have L2c := F.f_line (X.bar i) hc hcθ
  have L2θ := F.f_line (X.bar i) (c := P.θ) (by linarith) le_rfl
  have i1c := L1c.integrable_div (z := z) (c := c) (by intro h; linarith)
  have i1θ := L1θ.integrable_div (z := z) (c := P.θ) (by intro h; linarith)
  have i2c := L2c.integrable_div_add (z := z) (c := c) (by intro h; linarith)
  have i2θ := L2θ.integrable_div_add (z := z) (c := P.θ) (by intro h; linarith)
  rw [F.Cc_eq i i1c i2c, F.Cc_eq i i1θ i2θ]
  have h1 := shift_noPole (g := fun w => Γ.f F.D i w / (z - w)) hcθ
    (fun w h1 h2 => by
      refine (F.f_diff _ (by linarith) h2).div (differentiableAt_const _ |>.sub differentiableAt_id) ?_
      intro h
      have := congrArg Complex.re h
      simp at this
      linarith)
    (F.decay i hc le_rfl (den_sub z)) i1c i1θ
  have h2 := shift_noPole (g := fun w => Γ.f F.D (X.bar i) w / (z + w)) hcθ
    (fun w h1 h2 => by
      refine (F.f_diff _ (by linarith) h2).div (differentiableAt_const _ |>.add differentiableAt_id) ?_
      intro h
      have := congrArg Complex.re h
      simp at this
      linarith)
    (F.decay (X.bar i) hc le_rfl (den_add z)) i2c i2θ
  rw [h1, h2]

end Sol

end Selberg.Reflection
