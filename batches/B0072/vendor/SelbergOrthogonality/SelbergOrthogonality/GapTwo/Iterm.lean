module

public import SelbergOrthogonality.GapTwo.IContour
public import SelbergOrthogonality.GapTwo.ImBounds
public import SelbergOrthogonality.GapTwo.SaddleEst
public import SelbergOrthogonality.GapTwo.SaddleAngle

@[expose] public section

noncomputable section
open Real Complex MeasureTheory Set Filter Topology

namespace Selberg.GapTwo

theorem F1_eq_EC (f : Phase) (X : ℝ) {d : ℝ} (_hd : d ≠ 0) (L : ℝ) {Λ : ℝ} (hΛ : Λ ≠ 0)
    (w : ℂ) {η : ℂ} (hη : |η.im| < π) :
    F1 d f.lexp f.support (fun e => 2 * π * f e * Real.exp (e * L) / Λ)
        (Real.exp (f.lexp * L)) X Λ w η =
      EC f X (cexp (L + η)) * F2 d Λ w η := by
  have hζ : |((L : ℂ) + η).im| < π := by simpa using hη
  have hsc (c : ℝ) : cexp ((c : ℂ) * ((L : ℂ) + η)) = (Real.exp (c * L) : ℂ) * cexp (c * η) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    push_cast
    ring_nf
  unfold F1 F2 EC uX fC Psi Finsupp.sum
  simp only [cpow_cexp_of_im hζ]
  rw [hsc, ← Complex.exp_add]
  congr 1
  have hΛ' : (Λ : ℂ) ≠ 0 := by exact_mod_cast hΛ
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hs : ∑ e ∈ f.support, (f e : ℂ) * cexp ((e : ℂ) * ((L : ℂ) + η)) =
      (Λ : ℂ) / (2 * π) * ∑ e ∈ f.support,
        ((2 * π * f e * Real.exp (e * L) / Λ : ℝ) : ℂ) * cexp (e * η) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hsc]
    push_cast
    field_simp
  rw [hs]
  push_cast
  field_simp
  ring

theorem norm_F1_noX (d κ : ℝ) (S : Finset ℝ) (b : ℝ → ℝ) {Y X : ℝ} (hYX : 0 ≤ Y / X) (Λ : ℝ)
    (w η : ℂ) (hre : 0 ≤ (cexp (κ * η)).re) :
    ‖F1 d κ S b Y X Λ w η‖ ≤ Real.exp (-(Λ * (Psi d S b η).im) + (w * η).re) := by
  unfold F1
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.mul_im]
  nlinarith [mul_nonneg hYX hre]

theorem norm_EC_sub_one_small {d : ℝ} {f : Phase} (hf : f.Good d) {X : ℝ} (hX : 1 ≤ X) {z : ℂ}
    (hz : ‖z‖ ≤ 1) :
    ‖EC f X z - 1‖ ≤ 2 * Real.exp (1 + 2 * π * f.mass) * (1 + 2 * π * f.mass) * ‖z‖ ^ f.lowexp := by
  unfold EC
  have hu := norm_uX_le hf hX hz
  have hz1 : ‖z‖ ^ f.lowexp ≤ 1 := Real.rpow_le_one (norm_nonneg _) hz hf.lowexp_pos.le
  have hm : 0 ≤ f.mass := f.mass_nonneg
  have hre : max (uX f X z).re 0 ≤ 1 + 2 * π * f.mass := by
    refine max_le ((Complex.re_le_norm _).trans (hu.trans ?_)) (by positivity)
    calc (1 + 2 * π * f.mass) * ‖z‖ ^ f.lowexp ≤ (1 + 2 * π * f.mass) * 1 := by gcongr
      _ = _ := mul_one _
  calc ‖cexp (uX f X z) - 1‖ ≤ 2 * Real.exp (max (uX f X z).re 0) * ‖uX f X z‖ :=
        norm_exp_sub_one_le' _
    _ ≤ 2 * Real.exp (1 + 2 * π * f.mass) * ((1 + 2 * π * f.mass) * ‖z‖ ^ f.lowexp) := by
        gcongr
    _ = _ := by ring

theorem setInt_norm_le {g : ℝ → ℂ} {h : ℝ → ℝ} {A : Set ℝ} (hA : MeasurableSet A)
    (hh : Integrable h) (hh0 : ∀ u, 0 ≤ h u) (hb : ∀ u ∈ A, ‖g u‖ ≤ h u) :
    ‖∫ u in A, g u‖ ≤ ∫ u, h u := by
  refine (norm_integral_le_of_norm_le hh.integrableOn ?_).trans
    (setIntegral_le_integral hh (Eventually.of_forall hh0))
  exact (ae_restrict_iff' hA).mpr (Eventually.of_forall hb)

theorem wim_le (w : ℂ) (θ : ℝ) : -(w.im * θ) ≤ |w.im| * |θ| := by
  have := neg_abs_le (w.im * θ)
  rw [abs_mul] at this
  linarith

theorem estA {d : ℝ} {f : Phase} (hf : f.Good d) (hd : 0 < d) {X : ℝ} (hX : 1 ≤ X) (L : ℝ)
    {Λ : ℝ} (hΛ : 0 < Λ) {w : ℂ} (hw : 0 < w.re) {φ : ℝ} (hφ : |φ| < π)
    (hs : 0 < Real.sin (1 / d * φ)) :
    ‖∫ u in Iic (-L), (F1 d f.lexp f.support (fun e => 2 * π * f e * Real.exp (e * L) / Λ)
        (Real.exp (f.lexp * L)) X Λ w ((u : ℂ) + φ * I) - F2 d Λ w ((u : ℂ) + φ * I))‖ ≤
      2 * Real.exp (1 + 2 * π * f.mass) * (1 + 2 * π * f.mass) * Real.exp (f.lowexp * L) *
        Real.exp (|w.im| * |φ|) *
        (Λ ^ (-((w.re + f.lowexp) / (1 / d))) * expInt (Real.sin (1 / d * φ)) (1 / d) (w.re + f.lowexp)) := by
  set CA := 2 * Real.exp (1 + 2 * π * f.mass) * (1 + 2 * π * f.mass)
  have hlow := hf.lowexp_pos
  have hm := f.mass_nonneg
  have hCA : 0 ≤ CA := by unfold CA; positivity
  rw [← expInt_scale (s := Real.sin (1 / d * φ)) (p := 1 / d) (a := w.re + f.lowexp)
    (by positivity) hΛ, ← integral_const_mul]
  have hint := (integrable_exp_e (show 0 < Λ * Real.sin (1 / d * φ) by positivity)
    (show 0 < 1 / d by positivity) (show 0 < w.re + f.lowexp by positivity)).const_mul
    (CA * Real.exp (f.lowexp * L) * Real.exp (|w.im| * |φ|))
  refine setInt_norm_le measurableSet_Iic hint (fun u => by positivity) fun u hu => ?_
  have hη : |((u : ℂ) + φ * I).im| < π := by simpa using hφ
  rw [F1_eq_EC f X hd.ne' L hΛ.ne' w hη, ← sub_one_mul, norm_mul, norm_F2]
  have hz : ‖cexp ((L : ℂ) + ((u : ℂ) + φ * I))‖ = Real.exp (L + u) := by
    rw [Complex.norm_exp]; simp
  have hz1 : ‖cexp ((L : ℂ) + ((u : ℂ) + φ * I))‖ ≤ 1 := by
    rw [hz]; exact Real.exp_le_one_iff.mpr (by linarith [mem_Iic.mp hu])
  have hEC := norm_EC_sub_one_small hf hX hz1
  rw [hz, ← Real.exp_mul] at hEC
  calc ‖EC f X (cexp (↑L + (↑u + ↑φ * I))) - 1‖ *
        Real.exp (-(Λ * (Real.exp (1 / d * u) * Real.sin (1 / d * φ))) + (w.re * u - w.im * φ))
      ≤ CA * Real.exp ((L + u) * f.lowexp) *
          Real.exp (-(Λ * (Real.exp (1 / d * u) * Real.sin (1 / d * φ))) + (w.re * u - w.im * φ)) := by
        gcongr
    _ ≤ CA * Real.exp ((L + u) * f.lowexp) *
          Real.exp (-(Λ * (Real.exp (1 / d * u) * Real.sin (1 / d * φ))) + (w.re * u + |w.im| * |φ|)) := by
        gcongr
        linarith [wim_le w φ]
    _ = CA * Real.exp (f.lowexp * L) * Real.exp (|w.im| * |φ|) *
          Real.exp (-(Λ * Real.sin (1 / d * φ) * Real.exp (1 / d * u)) + (w.re + f.lowexp) * u) := by
        rw [mul_assoc CA, mul_assoc CA, mul_assoc CA, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 2
        ring

theorem tail_bound {g : ℝ → ℂ} {A : Set ℝ} (hA : MeasurableSet A) {c K Λ s p a : ℝ}
    (hAc : A ⊆ Ioi c) (hK : 0 ≤ K) (hΛ : 0 < Λ) (hs : 0 < s) (hp : 0 < p) (ha : 0 < a)
    (hb : ∀ u ∈ A, ‖g u‖ ≤ K * Real.exp (-(Λ * s * Real.exp (p * u)) + a * u)) :
    ‖∫ u in A, g u‖ ≤
      K * (Real.exp (-(Λ * (s / 2) * Real.exp (p * c))) * (Λ ^ (-(a / p)) * expInt (s / 2) p a)) := by
  have hint := integrable_exp_e (show 0 < Λ * s by positivity) hp ha
  have h1 : ‖∫ u in A, g u‖ ≤ ∫ u in A, K * Real.exp (-(Λ * s * Real.exp (p * u)) + a * u) :=
    norm_integral_le_of_norm_le (hint.const_mul K).integrableOn
      ((ae_restrict_iff' hA).mpr (Eventually.of_forall hb))
  have h2 : ∫ u in A, K * Real.exp (-(Λ * s * Real.exp (p * u)) + a * u) ≤
      ∫ u in Ioi c, K * Real.exp (-(Λ * s * Real.exp (p * u)) + a * u) :=
    setIntegral_mono_set (hint.const_mul K).integrableOn
      (Eventually.of_forall fun u => by positivity) (Eventually.of_forall hAc)
  have h3 := expInt_tail (c := c) hs hp ha hΛ
  refine h1.trans (h2.trans ?_)
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left h3 hK

theorem norm_F2_le (d Λ : ℝ) (w : ℂ) (u φ : ℝ) :
    ‖F2 d Λ w ((u : ℂ) + φ * I)‖ ≤ Real.exp (|w.im| * |φ|) *
      Real.exp (-(Λ * Real.sin (1 / d * φ) * Real.exp (1 / d * u)) + w.re * u) := by
  rw [norm_F2, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith [wim_le w φ]

theorem norm_F1_line_le (d κ : ℝ) (S : Finset ℝ) (b : ℝ → ℝ) {Y X : ℝ} (hYX : 0 ≤ Y / X) (Λ : ℝ)
    (w : ℂ) (u θ : ℝ) (hc : 0 ≤ Real.cos (κ * θ)) {m P : ℝ}
    (hm : m * P ≤ Λ * (Psi d S b ((u : ℂ) + θ * I)).im) :
    ‖F1 d κ S b Y X Λ w ((u : ℂ) + θ * I)‖ ≤ Real.exp (|w.im| * |θ|) *
      Real.exp (-(m * P) + w.re * u) := by
  have hre : 0 ≤ (cexp (κ * ((u : ℂ) + θ * I))).re := by
    rw [cexp_line_re]; exact mul_nonneg (Real.exp_pos _).le hc
  refine (norm_F1_noX d κ S b hYX Λ w _ hre).trans ?_
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have : ((w * ((u : ℂ) + θ * I))).re = w.re * u - w.im * θ := by
    simp [Complex.mul_re]
  rw [this]
  linarith [wim_le w θ]

theorem estD {d κ : ℝ} (S : Finset ℝ) (b : ℝ → ℝ) {Y X : ℝ} (hYX : 0 ≤ Y / X) {Λ : ℝ}
    (hΛ : 0 ≤ Λ) (w : ℂ) {φ r a : ℝ} (hr : 0 ≤ r) (hrφ : r ≤ φ) (hκ : 0 < κ)
    (hκφ : κ * φ ≤ π / 2)
    (hD : ∀ t : ℝ, |t| ≤ φ → a / 2 * t ^ 2 ≤ (Psi d S b ((1 - I) * t)).im) (ha : 0 ≤ a) :
    ‖(∫ t in (-φ)..φ, F1 d κ S b Y X Λ w ((1 - I) * t) * (1 - I)) -
        ∫ t in (-r)..r, F1 d κ S b Y X Λ w ((1 - I) * t) * (1 - I)‖ ≤
      2 * φ * (2 * Real.exp (2 * ‖w‖ * φ) * Real.exp (-(Λ * (a / 2) * r ^ 2))) := by
  set G := fun t : ℝ => F1 d κ S b Y X Λ w ((1 - I) * t) * (1 - I)
  have hcont : Continuous G := by
    have := (F1_differentiable d κ S b Y X Λ w).continuous
    fun_prop
  have hφ0 : 0 ≤ φ := hr.trans hrφ
  have hpt : ∀ t : ℝ, r ≤ |t| → |t| ≤ φ →
      ‖G t‖ ≤ 2 * Real.exp (2 * ‖w‖ * φ) * Real.exp (-(Λ * (a / 2) * r ^ 2)) := by
    intro t ht1 ht2
    simp only [G]
    rw [norm_mul]
    have hγ : ‖(1 : ℂ) - I‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one, Complex.norm_I]; norm_num)
    have hre : 0 ≤ (cexp (κ * ((1 - I) * (t : ℂ)))).re := by
      rw [show (κ : ℂ) * ((1 - I) * t) = ((κ * t : ℝ) : ℂ) + ((-(κ * t) : ℝ) : ℂ) * I by
        push_cast; ring, Complex.exp_re]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, mul_zero, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
        mul_one, zero_add]
      have ht3 := abs_le.mp ht2
      have hk1 : κ * t ≤ π / 2 := by nlinarith
      have hk2 : -(π / 2) ≤ κ * t := by nlinarith
      refine mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩)
      · linarith
      · linarith
    have h1 := norm_F1_noX d κ S b hYX Λ w ((1 - I) * t) hre
    have h2 : (w * ((1 - I) * t)).re ≤ 2 * ‖w‖ * φ := by
      have := Complex.re_le_norm (w * ((1 - I) * t))
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs] at this
      have hw := norm_nonneg w
      have h4 : ‖(1 : ℂ) - I‖ * |t| ≤ 2 * φ := mul_le_mul hγ ht2 (abs_nonneg _) (by norm_num)
      calc (w * ((1 - I) * t)).re ≤ ‖w‖ * (‖(1 : ℂ) - I‖ * |t|) := this
        _ ≤ ‖w‖ * (2 * φ) := mul_le_mul_of_nonneg_left h4 hw
        _ = 2 * ‖w‖ * φ := by ring
    have h3 : Λ * (a / 2 * r ^ 2) ≤ Λ * (Psi d S b ((1 - I) * t)).im := by
      refine mul_le_mul_of_nonneg_left (le_trans ?_ (hD t ht2)) hΛ
      have : r ^ 2 ≤ t ^ 2 := by
        rw [← sq_abs t]; exact pow_le_pow_left₀ hr ht1 2
      nlinarith
    calc ‖F1 d κ S b Y X Λ w ((1 - I) * t)‖ * ‖(1 : ℂ) - I‖
        ≤ Real.exp (-(Λ * (Psi d S b ((1 - I) * t)).im) + (w * ((1 - I) * t)).re) * 2 :=
          mul_le_mul h1 hγ (norm_nonneg _) (Real.exp_pos _).le
      _ ≤ Real.exp (-(Λ * (a / 2) * r ^ 2) + 2 * ‖w‖ * φ) * 2 :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) (by norm_num)
      _ = _ := by rw [Real.exp_add]; ring
  have hsplit : (∫ t in (-φ)..φ, G t) - ∫ t in (-r)..r, G t =
      (∫ t in (-φ)..(-r), G t) + ∫ t in r..φ, G t := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) (-φ) (-r)) (hcont.intervalIntegrable (μ := volume) (-r) φ)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) (-r) r) (hcont.intervalIntegrable (μ := volume) r φ)
    rw [← h1, ← h2]
    ring
  rw [hsplit]
  set B := 2 * Real.exp (2 * ‖w‖ * φ) * Real.exp (-(Λ * (a / 2) * r ^ 2))
  have hB1 : ‖∫ t in (-φ)..(-r), G t‖ ≤ B * |(-r) - (-φ)| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => by
      rw [uIoc_of_le (by linarith)] at ht
      exact hpt t (by rw [abs_of_nonpos (by linarith [ht.2] : t ≤ 0)]; linarith [ht.2])
        (by rw [abs_le]; constructor <;> linarith [ht.1, ht.2])
  have hB2 : ‖∫ t in r..φ, G t‖ ≤ B * |φ - r| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => by
      rw [uIoc_of_le hrφ] at ht
      exact hpt t (by rw [abs_of_pos (by linarith [ht.1] : 0 < t)]; linarith [ht.1]) (by
        rw [abs_le]; constructor <;> linarith [ht.1, ht.2])
  rw [abs_of_nonneg (by linarith)] at hB1
  rw [abs_of_nonneg (by linarith)] at hB2
  have hB0 : 0 ≤ B := by positivity
  calc ‖(∫ t in (-φ)..(-r), G t) + ∫ t in r..φ, G t‖ ≤ B * (-r - -φ) + B * (φ - r) :=
        (norm_add_le _ _).trans (add_le_add hB1 hB2)
    _ ≤ 2 * φ * B := by nlinarith

theorem iterm_abstract {d : ℝ} {f : Phase} (hf : f.Good d) (hd : 0 < d) {X : ℝ} (hX : 1 ≤ X)
    (L : ℝ) {Λ : ℝ} (hΛ : 0 < Λ) {w : ℂ} (hw : 0 < w.re) {ψ φ r mC mG a c c' : ℝ}
    (hψ : 0 < ψ) (hφ : 0 < φ) (hφ1 : φ ≤ 1) (hκφ : f.lexp * φ ≤ π / 2) (hφL : φ ≤ L)
    (hr : 0 ≤ r) (hrφ : r ≤ φ) (hmC : 0 < mC) (hmG : 0 < mG) (ha : 0 ≤ a) (hc : 0 < c)
    (hc' : 0 < c') (hs : 0 < Real.sin (1 / d * φ))
    (h1 : ∀ θ ∈ Icc (-φ) ψ, c ≤ Real.exp (f.lexp * L) / X * Real.cos (f.lexp * θ) -
      Λ * (2 * π * f f.lexp * Real.exp (f.lexp * L) / Λ) * Real.sin (f.lexp * θ))
    (h2 : ∀ θ ∈ Icc (min ψ φ) (max ψ φ), c' ≤ Λ * Real.sin (1 / d * θ))
    (hC : ∀ u, -L ≤ u → u ≤ -φ → mC * Real.exp (1 / d * u) ≤
      (Psi d f.support (fun e => 2 * π * f e * Real.exp (e * L) / Λ) ((u : ℂ) + φ * I)).im)
    (hG : ∀ u, φ ≤ u → mG * Real.exp (f.lexp * u) ≤
      (Psi d f.support (fun e => 2 * π * f e * Real.exp (e * L) / Λ)
        ((u : ℂ) + ((-φ : ℝ) : ℂ) * I)).im)
    (hD : ∀ t : ℝ, |t| ≤ φ → a / 2 * t ^ 2 ≤
      (Psi d f.support (fun e => 2 * π * f e * Real.exp (e * L) / Λ) ((1 - I) * t)).im) :
    ‖(∫ u : ℝ, (F1 d f.lexp f.support (fun e => 2 * π * f e * Real.exp (e * L) / Λ)
          (Real.exp (f.lexp * L)) X Λ w ((u : ℂ) + ψ * I) - F2 d Λ w ((u : ℂ) + ψ * I))) -
        ∫ t in (-r)..r, F1 d f.lexp f.support (fun e => 2 * π * f e * Real.exp (e * L) / Λ)
          (Real.exp (f.lexp * L)) X Λ w ((1 - I) * t) * (1 - I)‖ ≤
      2 * Real.exp (1 + 2 * π * f.mass) * (1 + 2 * π * f.mass) * Real.exp (f.lowexp * L) *
          Real.exp (|w.im| * |φ|) *
          (Λ ^ (-((w.re + f.lowexp) / (1 / d))) *
            expInt (Real.sin (1 / d * φ)) (1 / d) (w.re + f.lowexp)) +
        Real.exp (|w.im| * |φ|) * (Real.exp (-(Λ * (mC / 2) * Real.exp (1 / d * -L))) *
          (Λ ^ (-(w.re / (1 / d))) * expInt (mC / 2) (1 / d) w.re)) +
        Real.exp (|w.im| * |φ|) * (Real.exp (-(Λ * (Real.sin (1 / d * φ) / 2) * Real.exp (1 / d * -L))) *
          (Λ ^ (-(w.re / (1 / d))) * expInt (Real.sin (1 / d * φ) / 2) (1 / d) w.re)) +
        2 * φ * (2 * Real.exp (2 * ‖w‖ * φ) * Real.exp (-(Λ * (a / 2) * r ^ 2))) +
        Real.exp (|w.im| * |-φ|) * (Real.exp (-(Λ * (mG / 2) * Real.exp (f.lexp * φ))) *
          (Λ ^ (-(w.re / f.lexp)) * expInt (mG / 2) f.lexp w.re)) := by
  set b := fun e => 2 * π * f e * Real.exp (e * L) / Λ
  set κ := f.lexp
  set S := f.support
  set Y := Real.exp (κ * L)
  set G1 := F1 d κ S b Y X Λ w
  set G2 := F2 d Λ w
  have hκ : 0 < κ := hf.lexp_pos
  have hκS : κ ∈ S := hf.lexp_mem
  have hS : ∀ e ∈ S, 0 < e ∧ e ≤ κ := fun e he => ⟨hf.2.2.2 e he, (hf.mem_bounds he).2⟩
  have hκd : 1 / d < κ := by rw [div_lt_iff₀ hd]; linarith [hf.2.1, mul_comm d κ]
  have hYX : 0 ≤ Y / X := by positivity
  have hcont := (F1_differentiable d κ S b Y X Λ w).continuous
  have hcont2 := (F2_differentiable d Λ w).continuous
  have hctr := iterm_contour hd hκd hκS hS b Y X Λ hw hψ hφ (lt_min hc hc')
    (fun θ hθ => (min_le_left _ _).trans (h1 θ hθ)) (fun θ hθ => (min_le_right _ _).trans (h2 θ hθ))
  rw [hctr]
  obtain ⟨C3, hB3⟩ := F1_bound_left d κ hκS hS hd b Y X Λ w φ
  have hI1 : IntegrableOn (fun u : ℝ => G1 ((u : ℂ) + φ * I)) (Iic (-φ)) := by
    refine ((integrableOn_exp_mul_Iic hw (-φ)).const_mul C3).mono'
      ((line_cont hcont φ).aestronglyMeasurable) ?_
    refine (ae_restrict_iff' measurableSet_Iic).mpr (Eventually.of_forall fun u hu => ?_)
    exact hB3 u φ (le_trans hu (by linarith)) (by rw [abs_of_pos hφ])
  obtain ⟨C2, m2, hm2, hB2⟩ := F2_bound (Λ := Λ) hd hw (T := φ) hc'
  have hI2 : Integrable (fun u : ℝ => G2 ((u : ℂ) + φ * I)) :=
    integrable_of_exp_abs (line_cont hcont2 φ) (lt_min one_pos hw) fun u =>
      hB2 u φ (by rw [abs_of_pos hφ]) (h2 φ ⟨min_le_right _ _, le_max_right _ _⟩)
  have hsplitA : ∫ u in Iic (-φ), G1 ((u : ℂ) + φ * I) =
      (∫ u in Iic (-L), G1 ((u : ℂ) + φ * I)) + ∫ u in Ioc (-L) (-φ), G1 ((u : ℂ) + φ * I) := by
    rw [← Iic_union_Ioc_eq_Iic (show -L ≤ -φ by linarith)]
    exact setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
      (hI1.mono_set (Iic_subset_Iic.mpr (by linarith))) (hI1.mono_set Ioc_subset_Iic_self)
  have hsplitB : ∫ u : ℝ, G2 ((u : ℂ) + φ * I) =
      (∫ u in Iic (-L), G2 ((u : ℂ) + φ * I)) + ∫ u in Ioi (-L), G2 ((u : ℂ) + φ * I) :=
    (intervalIntegral.integral_Iic_add_Ioi hI2.integrableOn hI2.integrableOn).symm
  have hsubA : (∫ u in Iic (-L), G1 ((u : ℂ) + φ * I)) - ∫ u in Iic (-L), G2 ((u : ℂ) + φ * I) =
      ∫ u in Iic (-L), (G1 ((u : ℂ) + φ * I) - G2 ((u : ℂ) + φ * I)) :=
    (integral_sub (hI1.mono_set (Iic_subset_Iic.mpr (by linarith))) hI2.integrableOn).symm
  rw [hsplitA, hsplitB]
  have hφπ : |φ| < π := by rw [abs_of_pos hφ]; linarith [Real.pi_gt_three]
  have eA := estA hf hd hX L hΛ hw hφπ hs
  have eC : ‖∫ u in Ioc (-L) (-φ), G1 ((u : ℂ) + φ * I)‖ ≤
      Real.exp (|w.im| * |φ|) * (Real.exp (-(Λ * (mC / 2) * Real.exp (1 / d * -L))) *
        (Λ ^ (-(w.re / (1 / d))) * expInt (mC / 2) (1 / d) w.re)) := by
    refine tail_bound measurableSet_Ioc Ioc_subset_Ioi_self (Real.exp_pos _).le hΛ hmC
      (by positivity) hw fun u hu => ?_
    have hcos : 0 ≤ Real.cos (κ * φ) := Real.cos_nonneg_of_mem_Icc ⟨by nlinarith, hκφ⟩
    have := norm_F1_line_le d κ S b hYX Λ w u φ hcos (m := Λ * mC) (P := Real.exp (1 / d * u))
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hC u hu.1.le hu.2) hΛ.le)
    refine this.trans (le_of_eq ?_)
    congr 2
  have eB : ‖∫ u in Ioi (-L), G2 ((u : ℂ) + φ * I)‖ ≤
      Real.exp (|w.im| * |φ|) * (Real.exp (-(Λ * (Real.sin (1 / d * φ) / 2) * Real.exp (1 / d * -L))) *
        (Λ ^ (-(w.re / (1 / d))) * expInt (Real.sin (1 / d * φ) / 2) (1 / d) w.re)) := by
    refine tail_bound measurableSet_Ioi subset_rfl (Real.exp_pos _).le hΛ hs
      (by positivity) hw fun u _ => ?_
    refine (norm_F2_le d Λ w u φ).trans (le_of_eq ?_)
    congr 2
  have eG : ‖∫ u in Ioi φ, G1 ((u : ℂ) + ((-φ : ℝ) : ℂ) * I)‖ ≤
      Real.exp (|w.im| * |-φ|) * (Real.exp (-(Λ * (mG / 2) * Real.exp (κ * φ))) *
        (Λ ^ (-(w.re / κ)) * expInt (mG / 2) κ w.re)) := by
    refine tail_bound measurableSet_Ioi subset_rfl (Real.exp_pos _).le hΛ hmG
      hκ hw fun u hu => ?_
    have hcos : 0 ≤ Real.cos (κ * -φ) := by
      rw [mul_neg, Real.cos_neg]; exact Real.cos_nonneg_of_mem_Icc ⟨by nlinarith, hκφ⟩
    have := norm_F1_line_le d κ S b hYX Λ w u (-φ) hcos (m := Λ * mG) (P := Real.exp (κ * u))
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hG u (le_of_lt hu)) hΛ.le)
    refine this.trans (le_of_eq ?_)
    congr 2
  have eD := estD S b hYX hΛ.le w hr hrφ hκ (by linarith) hD ha
  set EA := ∫ u in Iic (-L), (G1 ((u : ℂ) + φ * I) - G2 ((u : ℂ) + φ * I))
  have hfinal : (∫ u in Iic (-L), G1 ((u : ℂ) + φ * I)) + (∫ u in Ioc (-L) (-φ), G1 ((u : ℂ) + φ * I)) +
        (∫ t in (-φ)..φ, G1 ((1 - I) * t) * (1 - I)) +
        (∫ u in Ioi φ, G1 ((u : ℂ) + ((-φ : ℝ) : ℂ) * I)) -
        ((∫ u in Iic (-L), G2 ((u : ℂ) + φ * I)) + ∫ u in Ioi (-L), G2 ((u : ℂ) + φ * I)) -
        ∫ t in (-r)..r, G1 ((1 - I) * t) * (1 - I) =
      EA + (∫ u in Ioc (-L) (-φ), G1 ((u : ℂ) + φ * I)) -
        (∫ u in Ioi (-L), G2 ((u : ℂ) + φ * I)) +
        ((∫ t in (-φ)..φ, G1 ((1 - I) * t) * (1 - I)) - ∫ t in (-r)..r, G1 ((1 - I) * t) * (1 - I)) +
        (∫ u in Ioi φ, G1 ((u : ℂ) + ((-φ : ℝ) : ℂ) * I)) := by
    rw [← hsubA]; ring
  rw [hfinal]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add eA eC)) eB)) eD)) eG)

end Selberg.GapTwo
