module

public import SelbergOrthogonality.Reflection.Setup

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Set Topology Metric

namespace Selberg.Reflection

lemma integrable_two_add_rpow {σ : ℝ} (hσ : 1 < σ) :
    Integrable (fun t : ℝ => (2 + |t|) ^ (-σ)) := by
  have h := integrable_one_add_norm (E := ℝ) (μ := volume) (r := σ) (by simpa using hσ)
  refine h.mono' ?_ (Eventually.of_forall fun t => ?_)
  · exact (Continuous.rpow_const (by fun_prop) (fun t => Or.inl (by positivity))).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)

def Mz (d : ℝ) (z : ℂ) : ℝ := (2 + |z.im|) / d + 1

lemma Mz_pos {d : ℝ} (hd : 0 < d) (z : ℂ) : 0 < Mz d z := by
  unfold Mz; positivity

lemma two_add_le_mul {z : ℂ} {c d : ℝ} (hd : 0 < d) (hz : d ≤ |z.re - c|) (t : ℝ) :
    2 + |t| ≤ Mz d z * ‖z - pt c t‖ := by
  have h1 : d ≤ ‖z - pt c t‖ := hz.trans (by
    have := Complex.abs_re_le_norm (z - pt c t); simpa using this)
  have h2 : |z.im - t| ≤ ‖z - pt c t‖ := by
    have := Complex.abs_im_le_norm (z - pt c t); simpa using this
  have h3 : |t| ≤ |z.im| + |z.im - t| := by
    have := abs_sub_abs_le_abs_sub t z.im
    rw [abs_sub_comm] at this
    linarith
  unfold Mz
  have e : (2 + |z.im|) / d * d = 2 + |z.im| := by field_simp
  have hn := norm_nonneg (z - pt c t)
  have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (2 + |z.im|) / d)
  nlinarith

def Lint (a : ℝ → ℂ) (c : ℝ) (z : ℂ) : ℂ := ∫ t, a t / (z - pt c t)

structure LineFn (a : ℝ → ℂ) (K s : ℝ) : Prop where
  cont : Continuous a
  K_nonneg : 0 ≤ K
  s_pos : 0 < s
  bound : ∀ t, ‖a t‖ ≤ K * (2 + |t|) ^ (-s)

lemma sub_pt_ne {z : ℂ} {c : ℝ} (hz : z.re ≠ c) (t : ℝ) : z - pt c t ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this
  exact hz (by linarith)

namespace LineFn

variable {a : ℝ → ℂ} {K s : ℝ} (ha : LineFn a K s)
include ha

lemma integrand_bound {z : ℂ} {c d : ℝ} (hd : 0 < d) (hz : d ≤ |z.re - c|) (n : ℕ) (t : ℝ) :
    ‖a t / (z - pt c t) ^ (n + 1)‖ ≤ K * Mz d z ^ (n + 1) * (2 + |t|) ^ (-(s + (n + 1))) := by
  have hM := Mz_pos hd z
  have h2 : 0 < 2 + |t| := by positivity
  have hle := two_add_le_mul hd hz t
  have hn : 0 < ‖z - pt c t‖ := by
    have := hd.trans_le hz
    exact norm_pos_iff.mpr (sub_pt_ne (by intro h; rw [h, sub_self, abs_zero] at this; linarith) t)
  rw [norm_div, norm_pow, div_le_iff₀ (by positivity)]
  have hb := ha.bound t
  have e : (2 + |t|) ^ (-(s + (n + 1 : ℕ))) * (2 + |t|) ^ (n + 1) = (2 + |t|) ^ (-s) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add h2]; congr 1; ring
  have hp : (2 + |t|) ^ (n + 1) ≤ (Mz d z * ‖z - pt c t‖) ^ (n + 1) :=
    pow_le_pow_left₀ h2.le hle _
  calc ‖a t‖ ≤ K * (2 + |t|) ^ (-s) := hb
    _ = K * ((2 + |t|) ^ (-(s + (n + 1 : ℕ))) * (2 + |t|) ^ (n + 1)) := by rw [e]
    _ ≤ K * ((2 + |t|) ^ (-(s + (n + 1 : ℕ))) * (Mz d z * ‖z - pt c t‖) ^ (n + 1)) := by
        apply mul_le_mul_of_nonneg_left _ ha.K_nonneg
        exact mul_le_mul_of_nonneg_left hp (Real.rpow_pos_of_pos h2 _).le
    _ = _ := by push_cast; rw [mul_pow]; ring

lemma integrable_pow {z : ℂ} {c : ℝ} (hz : z.re ≠ c) (n : ℕ) :
    Integrable (fun t => a t / (z - pt c t) ^ (n + 1)) := by
  have hd : 0 < |z.re - c| := abs_pos.mpr (sub_ne_zero.mpr hz)
  have hint := (integrable_two_add_rpow (σ := s + (n + 1)) (by
    have := ha.s_pos; have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith)).const_mul
    (K * Mz |z.re - c| z ^ (n + 1))
  refine hint.mono' ?_ (Eventually.of_forall fun t => ?_)
  · have hc : Continuous fun t : ℝ => z - pt c t := by unfold pt; fun_prop
    exact (ha.cont.div (hc.pow _) (fun t => pow_ne_zero _ (sub_pt_ne hz t))).aestronglyMeasurable
  · have := ha.integrand_bound hd le_rfl n t
    linarith

lemma integrable_div {z : ℂ} {c : ℝ} (hz : z.re ≠ c) :
    Integrable (fun t => a t / (z - pt c t)) := by
  simpa using ha.integrable_pow hz 0

lemma integrable_div_add {z : ℂ} {c : ℝ} (hz : z.re ≠ -c) :
    Integrable (fun t => a t / (z + pt c t)) := by
  have h := (ha.integrable_div (z := -z) (c := c) (by simp; intro h; exact hz (by linarith))).neg
  refine h.congr (Eventually.of_forall fun t => ?_)
  have e : z + pt c t = -(-z - pt c t) := by ring
  simp only [e, div_neg, Pi.neg_apply]

lemma hasDerivAt_Lint {z₀ : ℂ} {c : ℝ} (hz₀ : z₀.re ≠ c) :
    HasDerivAt (Lint a c) (∫ t, -(a t / (z₀ - pt c t) ^ 2)) z₀ := by
  set ε := |z₀.re - c| / 2 with hε
  have hε0 : 0 < ε := by have := abs_pos.mpr (sub_ne_zero.mpr hz₀); rw [hε]; linarith
  have hball : ∀ z ∈ ball z₀ ε, ε ≤ |z.re - c| ∧ |z.im| ≤ |z₀.im| + ε := by
    intro z hz
    rw [mem_ball, Complex.dist_eq] at hz
    have h1 : |z.re - z₀.re| ≤ ‖z - z₀‖ := by
      rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _
    have h2 : |z.im - z₀.im| ≤ ‖z - z₀‖ := by
      rw [← Complex.sub_im]; exact Complex.abs_im_le_norm _
    constructor
    · have := abs_sub_abs_le_abs_sub (z₀.re - c) (z.re - c)
      have e : z₀.re - c - (z.re - c) = -(z.re - z₀.re) := by ring
      rw [e, abs_neg] at this
      rw [hε] at hz ⊢
      linarith
    · have := abs_sub_abs_le_abs_sub z.im z₀.im
      linarith
  set M := (2 + (|z₀.im| + ε)) / ε + 1
  have hMz : ∀ z ∈ ball z₀ ε, Mz ε z ≤ M := by
    intro z hz
    unfold Mz
    have := (hball z hz).2
    show (2 + |z.im|) / ε + 1 ≤ (2 + (|z₀.im| + ε)) / ε + 1
    gcongr
  have hM0 : 0 ≤ M := by positivity
  have hK := ha.K_nonneg
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z t => a t / (z - pt c t)) (F' := fun z t => -(a t / (z - pt c t) ^ 2))
    (bound := fun t => K * M ^ 2 * (2 + |t|) ^ (-(s + 2)))
    (ball_mem_nhds z₀ hε0) ?_ ?_ ?_ ?_ ?_ ?_).2
  · filter_upwards [ball_mem_nhds z₀ hε0] with z hz
    have hre : z.re ≠ c := by
      intro h; have := (hball z hz).1; rw [h, sub_self, abs_zero] at this; linarith
    have := (ha.integrable_pow hre 0)
    simp only [zero_add, pow_one] at this
    exact this.aestronglyMeasurable
  · have := ha.integrable_pow hz₀ 0
    simp only [zero_add, pow_one] at this
    exact this
  · exact (ha.integrable_pow hz₀ 1).neg.aestronglyMeasurable
  · refine Eventually.of_forall fun t z hz => ?_
    have h := ha.integrand_bound hε0 (hball z hz).1 1 t
    rw [norm_neg]
    have hMz' := hMz z hz
    have hMp : 0 ≤ Mz ε z := (Mz_pos hε0 z).le
    have hr : 0 ≤ (2 + |t|) ^ (-(s + 2)) := Real.rpow_nonneg (by positivity) _
    have e : (-(s + (((1 : ℕ) : ℝ) + 1)) : ℝ) = -(s + 2) := by push_cast; ring
    calc ‖a t / (z - pt c t) ^ 2‖ = ‖a t / (z - pt c t) ^ (1 + 1)‖ := rfl
      _ ≤ K * Mz ε z ^ (1 + 1) * (2 + |t|) ^ (-(s + (((1 : ℕ) : ℝ) + 1)) : ℝ) := h
      _ = K * Mz ε z ^ 2 * (2 + |t|) ^ (-(s + 2)) := by rw [e]
      _ ≤ K * M ^ 2 * (2 + |t|) ^ (-(s + 2)) := by gcongr
  · exact (integrable_two_add_rpow (by linarith [ha.s_pos])).const_mul _
  · refine Eventually.of_forall fun t z hz => ?_
    have hre : z.re ≠ c := by
      intro h; have := (hball z hz).1; rw [h, sub_self, abs_zero] at this; linarith
    have hne := sub_pt_ne hre t
    have h1 : HasDerivAt (fun z => z - pt c t) 1 z := (hasDerivAt_id z).sub_const _
    have h2 := (h1.inv hne).const_mul (a t)
    convert h2 using 1
    · funext w; rw [div_eq_mul_inv]; rfl
    · field_simp

end LineFn

end Selberg.Reflection
