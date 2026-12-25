module

public import SelbergOrthogonality.Reflection
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Slope

@[expose] public section

noncomputable section

open Filter Finset Real Set
open scoped Topology ComplexConjugate

namespace Selberg

private def logRadius (y x : ℝ) : ℝ := log (x ^ 2 + y ^ 2) / 2

private theorem logRadius_deriv {x y : ℝ} (hx : 0 < x) :
    HasDerivAt (logRadius y) (x / (x ^ 2 + y ^ 2)) x := by
  have hpos : 0 < x ^ 2 + y ^ 2 := by positivity
  have h := ((((hasDerivAt_id x).pow 2).add_const (y ^ 2)).log hpos.ne').div_const 2
  convert h using 1
  · rfl
  · simp only [id_eq, Pi.pow_apply, Nat.reduceSub, pow_one, Nat.cast_ofNat, mul_one]
    field_simp

private theorem logRadius_concave (y : ℝ) : ConcaveOn ℝ (Ioi |y|) (logRadius y) := by
  have hpos (x : ℝ) (hx : x ∈ Ioi |y|) : 0 < x := (abs_nonneg y).trans_lt hx
  have hd (x : ℝ) (hx : x ∈ Ioi |y|) := logRadius_deriv (y := y) (hpos x hx)
  apply AntitoneOn.concaveOn_of_deriv (convex_Ioi _)
  · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
  · rw [interior_Ioi]
    intro x hx
    exact (hd x hx).differentiableAt.differentiableWithinAt
  simp only [interior_Ioi]
  intro x hx v hv hxv
  have hpx := hpos x hx
  have hpv := hpos v hv
  rw [(hd x hx).deriv, (hd v hv).deriv, div_le_div_iff₀ (by positivity) (by positivity)]
  have hyy : y ^ 2 ≤ x * v := by
    rw [← sq_abs, pow_two]
    exact mul_le_mul hx.le hv.le (abs_nonneg _) hpx.le
  nlinarith [mul_nonneg (sub_nonneg.mpr hxv) (sub_nonneg.mpr hyy)]

private theorem logRadius_eq (z : ℂ) (hz : 0 < z.re) :
    log ‖z‖ = logRadius z.im z.re := by
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr fun h => by simp [h] at hz
  unfold logRadius
  rw [pow_two z.re, pow_two z.im, ← Complex.normSq_apply, ← Complex.sq_norm, log_pow,
    Nat.cast_ofNat]
  ring

private theorem norm_add_real_mono {z : ℂ} (hz : 0 < z.re) {b : ℝ} (hb : 0 ≤ b) :
    ‖z‖ ≤ ‖z + (b : ℂ)‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.ofReal_re, Complex.add_im,
    Complex.ofReal_im, add_zero]
  nlinarith [mul_nonneg hz.le hb, sq_nonneg b]

private theorem gammaProduct_step {z : ℂ} {b : ℝ} (hz : |z.im| < z.re) (hb : 0 ≤ b)
    {m : ℕ} (hm : b < m) :
    ‖z‖ / ‖z + (b : ℂ)‖ ≤ (‖z + (m : ℂ)‖ / ‖z + (m : ℂ) + 1‖) ^ b := by
  have hz₀ : 0 < z.re := (abs_nonneg z.im).trans_lt hz
  have hx (c : ℝ) (hc : 0 ≤ c) : z.re + c ∈ Ioi |z.im| := by
    exact hz.trans_le (le_add_of_nonneg_right hc)
  have hm₀ : 0 < (m : ℝ) := hb.trans_lt hm
  let f := logRadius z.im
  have hconc : ConcaveOn ℝ (Ioi |z.im|) f := logRadius_concave _
  have ha : b / m * f (z.re + m) + (1 - b / m) * f z.re ≤ f (z.re + b) := by
    have he : b / m * (z.re + m) + (1 - b / m) * z.re = z.re + b := by
      field_simp
      ring
    have hj := hconc.2 (hx m hm₀.le) hz (div_nonneg hb hm₀.le)
      (sub_nonneg.mpr ((div_le_iff₀ hm₀).mpr (by simpa using hm.le)))
      (by ring : b / m + (1 - b / m) = 1)
    simpa only [smul_eq_mul, he] using hj
  have hs := hconc.slope_anti_adjacent hz (hx ((m : ℝ) + 1) (by positivity))
    (show z.re < z.re + m by linarith) (show z.re + m < z.re + ((m : ℝ) + 1) by linarith)
  rw [show z.re + ((m : ℝ) + 1) - (z.re + m) = 1 by ring,
    show z.re + (m : ℝ) - z.re = m by ring, div_one] at hs
  have hlog : f z.re - f (z.re + b) ≤ b * (f (z.re + m) - f (z.re + ((m : ℝ) + 1))) := by
    have h₁ := mul_le_mul_of_nonneg_left hs hb
    have h₂ : b / m * (f (z.re + m) - f z.re) ≤ f (z.re + b) - f z.re := by linarith
    rw [← mul_div_assoc, mul_div_right_comm] at h₁
    linarith
  have hreal (c : ℝ) (hc : 0 ≤ c) : log ‖z + (c : ℂ)‖ = f (z.re + c) := by
    rw [logRadius_eq _ (by simp; positivity)]
    simp [f]
  have hn (c : ℝ) (hc : 0 ≤ c) : 0 < ‖z + (c : ℂ)‖ := by
    apply norm_pos_iff.mpr
    intro he
    have ht := congrArg Complex.re he
    simp at ht
    linarith
  have he := exp_le_exp.mpr hlog
  have hbase : log ‖z‖ = f z.re := logRadius_eq z hz₀
  have hratio₁ : 0 < ‖z‖ / ‖z + (b : ℂ)‖ :=
    div_pos (norm_pos_iff.mpr (fun h => by simp [h] at hz₀)) (hn b hb)
  have hratio₂ : 0 < ‖z + ((m : ℝ) : ℂ)‖ / ‖z + (((m : ℝ) + 1 : ℝ) : ℂ)‖ :=
    div_pos (hn m hm₀.le) (hn ((m : ℝ) + 1) (by positivity))
  rw [← hbase, ← hreal b hb, ← hreal m hm₀.le, ← hreal ((m : ℝ) + 1) (by positivity),
    ← log_div (norm_pos_iff.mpr (fun h => by simp [h] at hz₀)).ne' (hn b hb).ne',
    exp_log hratio₁, ← log_div (hn m hm₀.le).ne' (hn ((m : ℝ) + 1) (by positivity)).ne',
    mul_comm b, ← rpow_def_of_pos hratio₂] at he
  simpa only [Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one, ← add_assoc] using he

private theorem gammaProduct_bound {z : ℂ} (hz : 0 < z.re) {b : ℝ} (hb : 0 ≤ b)
    {J m : ℕ} (hJ : |z.im| < z.re + (J : ℝ)) (hm : b < m) (n : ℕ) (hn : J ≤ n) :
    (∏ k ∈ range n, ‖z + (k : ℂ)‖ / ‖z + (k : ℂ) + (b : ℂ)‖) ≤
      (‖z + ((J + m : ℕ) : ℂ)‖ / ‖z + ((n + m : ℕ) : ℂ)‖) ^ b := by
  have hnz (k : ℕ) : 0 < ‖z + (k : ℂ)‖ := by
    apply norm_pos_iff.mpr
    intro h
    have he := congrArg Complex.re h
    simp at he
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hr (k : ℕ) : 0 ≤ ‖z + (k : ℂ)‖ / ‖z + (k : ℂ) + (b : ℂ)‖ := by positivity
  induction n, hn using Nat.le_induction with
  | base =>
      rw [div_self (hnz _).ne', one_rpow]
      apply prod_le_one₀ (fun k _ => hr k)
      intro k _
      apply div_le_one_of_le₀ _ (norm_nonneg _)
      exact norm_add_real_mono (by simp; positivity) hb
  | succ k hk ih =>
      rw [prod_range_succ]
      have hs := gammaProduct_step (z := z + (k : ℂ))
        (by simp; exact hJ.trans_le (by gcongr)) hb hm
      push_cast at hs ⊢
      refine (mul_le_mul ih hs (hr k) (by positivity)).trans_eq ?_
      push_cast
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      congr 1
      have hkn := (hnz (k + m)).ne'
      push_cast at hkn
      rw [← add_assoc] at hkn
      rw [← add_assoc]
      have he : z + ((k : ℂ) + 1 + m) = z + ↑k + ↑m + 1 := by ring
      rw [he, ← add_assoc z (k : ℂ) (m : ℂ)]
      field_simp

theorem gamma_ratio_le {z : ℂ} (hz : 0 < z.re) {b : ℝ} (hb : 0 ≤ b) :
    ‖Complex.Gamma (z + (b : ℂ)) / Complex.Gamma z‖ ≤
      (2 + ‖z‖ + |z.im| + b) ^ b := by
  let J := ⌊|z.im|⌋₊ + 1
  let m := ⌊b⌋₊ + 1
  have hJ : |z.im| < z.re + J := by
    have h := Nat.lt_floor_add_one |z.im|
    push_cast [J]
    linarith
  have hm : b < (m : ℝ) := by simpa [m] using Nat.lt_floor_add_one b
  have hlim := ((Complex.GammaSeq_tendsto_Gamma (z + (b : ℂ))).div
    (Complex.GammaSeq_tendsto_Gamma z) (Complex.Gamma_ne_zero_of_re_pos hz)).norm
  apply le_of_tendsto hlim
  filter_upwards [eventually_ge_atTop J, eventually_gt_atTop (0 : ℕ)] with n hn hn₀
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn₀
  have hnorm (k : ℕ) (c : ℝ) (hc : 0 ≤ c) : 0 < ‖z + (k : ℂ) + (c : ℂ)‖ := by
    apply norm_pos_iff.mpr
    intro h
    have he := congrArg Complex.re h
    simp at he
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hprod (c : ℝ) (hc : 0 ≤ c) :
      0 < ∏ k ∈ range (n + 1), ‖z + (k : ℂ) + (c : ℂ)‖ :=
    Finset.prod_pos fun k _ => hnorm k c hc
  have he : ‖Complex.GammaSeq (z + (b : ℂ)) n / Complex.GammaSeq z n‖ =
      (n : ℝ) ^ b * ∏ k ∈ range (n + 1), ‖z + (k : ℂ)‖ / ‖z + (k : ℂ) + (b : ℂ)‖ := by
    have hf : (n.factorial : ℝ) ≠ 0 := by positivity
    have ha : ∏ k ∈ range (n + 1), ‖z + (k : ℂ)‖ ≠ 0 := by simpa using (hprod 0 le_rfl).ne'
    have hb' := (hprod b hb).ne'
    unfold Complex.GammaSeq
    simp only [norm_div, norm_mul, norm_prod, Complex.norm_natCast]
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp,
      Complex.norm_cpow_eq_rpow_re_of_pos hp, Complex.add_re, Complex.ofReal_re, prod_div_distrib]
    simp_rw [add_right_comm z (b : ℂ)]
    rw [Real.rpow_add hp]
    have hn' := (rpow_pos_of_pos hp z.re).ne'
    field_simp
  have hn' : (n : ℝ) ≤ ‖z + ((n + 1 + m : ℕ) : ℂ)‖ := by
    apply le_trans _ (Complex.re_le_norm _)
    push_cast
    simp only [Complex.add_re, Complex.natCast_re, Complex.one_re]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hsum : ‖z + ((J + m : ℕ) : ℂ)‖ ≤ 2 + ‖z‖ + |z.im| + b := by
    apply (norm_add_le _ _).trans
    rw [Complex.norm_natCast]
    push_cast [J, m]
    linarith [Nat.floor_le (abs_nonneg z.im), Nat.floor_le hb]
  change ‖Complex.GammaSeq (z + (b : ℂ)) n / Complex.GammaSeq z n‖ ≤ _
  rw [he]
  refine (mul_le_mul_of_nonneg_left (gammaProduct_bound hz hb hJ hm (n+1) (by omega))
    (rpow_nonneg hp.le _)).trans ?_
  rw [← Real.mul_rpow hp.le (by positivity)]
  apply rpow_le_rpow (by positivity) _ hb
  rw [← mul_div_assoc]
  have hden : 0 < ‖z + ((n + 1 + m : ℕ) : ℂ)‖ := hp.trans_le hn'
  rw [div_le_iff₀ hden]
  calc
    _ ≤ (n : ℝ) * (2 + ‖z‖ + |z.im| + b) := mul_le_mul_of_nonneg_left hsum hp.le
    _ ≤ _ := by
      rw [mul_comm (2 + ‖z‖ + |z.im| + b)]
      exact mul_le_mul_of_nonneg_right hn' (by positivity)

theorem gamma_upper_exact {z : ℂ} {b : ℝ} (hz : 0 < z.re) (hb : 0 ≤ b) (a : ℝ) :
    Upper (gammaRatio z a b) b := by
  let C := 2 + ‖z‖ + |z.im| + b + 2 * |a|
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C ^ b, rpow_pos_of_pos hC _, fun t => ?_⟩
  have he : gammaRatio z a b t =
      Complex.Gamma (vertical z a t + (b : ℂ)) / Complex.Gamma (vertical z a t) := by
    rw [gammaRatio, div_eq_mul_inv]
    unfold vertical
    rw [add_right_comm]
  rw [he, ← Real.mul_rpow hC.le (by positivity)]
  refine (gamma_ratio_le (by simpa) hb).trans (rpow_le_rpow (by positivity) ?_ hb)
  have hn : ‖vertical z a t‖ ≤ ‖z‖ + |a| * |t| := by
    apply (norm_add_le _ _).trans
    simp [Complex.norm_real, Real.norm_eq_abs]
  have hi : |(vertical z a t).im| ≤ |z.im| + |a| * |t| := by
    simp only [vertical_im, ← abs_mul]
    exact abs_add_le _ _
  dsimp [C]
  linarith [mul_nonneg (show 0 ≤ 2 + ‖z‖ + |z.im| + b by positivity) (abs_nonneg t),
    abs_nonneg a]

theorem Continuation.oscillation_reflection_bound {a : Coeff} {A : Archimedean}
    {m : ℕ} {g : ℂ → ℂ} (h : Continuation a A m g) {σ : ℝ}
    (hσ₁ : 1 / 2 ≤ σ) (hσ₂ : σ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, ‖value m g (line (1 - σ) t)‖ ≤
      C * (1 + |t|) ^ (A.degree * (σ - 1 / 2)) * ‖value m g (line σ t)‖ := by
  let B := σ - 1
  have hb (j : Fin A.r) : 0 < (A.base B j).re := by
    rw [Archimedean.base, Complex.sub_re, Complex.re_ofReal_mul]
    change 0 < (A.shift j).re - A.weight j * (σ - 1)
    nlinarith [A.hs j, mul_neg_of_pos_of_neg (A.hw j) (sub_neg.mpr hσ₂)]
  have hs (j : Fin A.r) : 0 ≤ A.span B j := by
    exact mul_nonneg (A.hw j).le (by dsimp [B]; linarith)
  have hq : Upper (A.quotient B) (A.degree * (σ - 1 / 2)) := by
    have hu := Upper.prod univ (F := fun j => gammaRatio (A.base B j) (A.weight j) (A.span B j))
      (a := A.span B) fun j _ => gamma_upper_exact (hb j) (hs j) (A.weight j)
    have hsum : ∑ j, A.span B j = A.degree * (σ - 1 / 2) := by
      simp only [Archimedean.span, ← sum_mul, Archimedean.degree, B]
      ring
    rw [hsum] at hu
    exact hu
  obtain ⟨C, hC, hq⟩ := hq
  have hQ := rpow_pos_of_pos A.hQ (1 + 2 * B)
  refine ⟨A.Q ^ (1 + 2 * B) * C, mul_pos hQ hC, fun t => ?_⟩
  have hr : 1 - conj (line (1 - σ) t) = line σ t := by
    simpa only [show -B = 1 - σ by dsimp [B]; ring, show 1 + B = σ by dsimp [B]; ring]
      using line_reflect B t
  have hl := h.equation (line (1 - σ) t) (by simp; linarith) (by simp; linarith)
  change A.factor (line (1 - σ) t) * value m g (line (1 - σ) t) =
    A.root * conj (A.factor (1 - conj (line (1 - σ) t)) *
      value m g (1 - conj (line (1 - σ) t))) at hl
  have hf := congrArg norm (hl)
  rw [hr, norm_mul, norm_mul, A.hr, one_mul, Complex.norm_conj, norm_mul] at hf
  have hfn : 0 < ‖A.factor (line (1 - σ) t)‖ :=
    norm_pos_iff.mpr (A.factor_ne (by simp; linarith))
  have hid : ‖value m g (line (1 - σ) t)‖ =
      (‖A.factor (line σ t)‖ * ‖A.reciprocal (line (1 - σ) t)‖) *
        ‖value m g (line σ t)‖ := by
    rw [A.reciprocal_eq, norm_inv]
    field_simp
    linarith
  have hquot : ‖A.factor (line σ t)‖ * ‖A.reciprocal (line (1 - σ) t)‖ =
      A.Q ^ (1 + 2 * B) * ‖A.quotient B t‖ := by
    simpa only [show -B = 1 - σ by dsimp [B]; ring, show 1 + B = σ by dsimp [B]; ring]
      using A.quotient_norm B t
  rw [hid, hquot, mul_assoc (A.Q ^ _) C]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hq t) hQ.le)
    (norm_nonneg _)

end Selberg
