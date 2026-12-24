module

public import SelbergOrthogonality.TwistPrimitive.GammaLog

@[expose] public section

noncomputable section

open Complex Filter Set
open scoped ComplexConjugate Topology

namespace Selberg.Explicit

lemma log_succ_le_sum (N : ℕ) :
    Real.log ((N : ℝ) + 1) ≤ ∑ m ∈ Finset.range N, 1 / ((m : ℝ) + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    push_cast
    have h1 : (0 : ℝ) < N + 1 := by positivity
    have h2 : Real.log ((N : ℝ) + 1 + 1) =
        Real.log ((N : ℝ) + 1) + Real.log (((N : ℝ) + 2) / (N + 1)) := by
      rw [← Real.log_mul h1.ne' (by positivity)]
      congr 1
      field_simp
      ring
    have h3 : Real.log (((N : ℝ) + 2) / (N + 1)) ≤ 1 / ((N : ℝ) + 1) := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (N + 2) / (N + 1) by positivity)
      have e : ((N : ℝ) + 2) / (N + 1) - 1 = 1 / (N + 1) := by field_simp; ring
      linarith
    rw [h2]
    linarith

lemma digamma_add_one {z : ℂ} (hz : 0 < z.re) :
    Complex.digamma (z + 1) = Complex.digamma z + 1 / z := by
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have hn : ∀ m : ℕ, z ≠ -m := fun m h => by
    rw [h] at hz
    simp at hz
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hG := Complex.Gamma_ne_zero hn
  have hd := Complex.differentiableAt_Gamma z hn
  have he : (fun w => Complex.Gamma (w + 1)) =ᶠ[𝓝 z] fun w => w * Complex.Gamma w := by
    filter_upwards [eventually_ne_nhds hz0] with w hw
    exact Complex.Gamma_add_one w hw
  have hder : deriv Complex.Gamma (z + 1) = Complex.Gamma z + z * deriv Complex.Gamma z := by
    have h1 : deriv (fun w => Complex.Gamma (w + 1)) z = deriv Complex.Gamma (z + 1) :=
      deriv_comp_add_const (f := Complex.Gamma) 1 z
    rw [← h1, he.deriv_eq, ((hasDerivAt_id' (x := z)).fun_mul hd.hasDerivAt).deriv]
    ring
  rw [Complex.digamma, logDeriv_apply, logDeriv_apply, hder, Complex.Gamma_add_one z hz0]
  field_simp
  ring

lemma re_digamma_ge_of_one_le {z : ℂ} (hx : 1 ≤ z.re) (hy : z.re + 1 ≤ |z.im|) :
    Real.log (|z.im| - z.re) - 1 - Real.eulerMascheroniConstant ≤ (Complex.digamma z).re := by
  set x := z.re with hxdef
  set y := z.im with hydef
  have hs := Complex.hasSum_re (hasSum_digamma_of_re_pos (by linarith : 0 < z.re))
  have hy0 : 0 < |y| := by linarith
  have hy2 : 0 < y ^ 2 := by rw [← sq_abs]; positivity
  have hterm : ∀ m : ℕ, (((m : ℂ) + 1)⁻¹ - (z + m)⁻¹).re =
      1 / ((m : ℝ) + 1) - (x + m) / ((x + m) ^ 2 + y ^ 2) := by
    intro m
    have e1 : ((m : ℂ) + 1)⁻¹ = (((m : ℝ) + 1)⁻¹ : ℝ) := by push_cast; rfl
    rw [Complex.sub_re, e1, Complex.ofReal_re, Complex.inv_re, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.natCast_re, Complex.add_im, Complex.natCast_im, add_zero]
    rw [one_div, ← hxdef, ← hydef]
    congr 1
    congr 1
    ring
  have hnn : ∀ m : ℕ, 0 ≤ (((m : ℂ) + 1)⁻¹ - (z + m)⁻¹).re := by
    intro m
    rw [hterm, sub_nonneg, div_le_div_iff₀ (by positivity) (by positivity)]
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith
  set N := ⌊|y| - x⌋₊ with hN
  have hN1 : (N : ℝ) ≤ |y| - x := Nat.floor_le (by linarith)
  have hN2 : |y| - x < N + 1 := Nat.lt_floor_add_one _
  have hlow : ∀ m ∈ Finset.range N, 1 / ((m : ℝ) + 1) - 1 / |y| ≤
      (((m : ℂ) + 1)⁻¹ - (z + m)⁻¹).re := by
    intro m hm
    rw [Finset.mem_range] at hm
    have hm' : (m : ℝ) + 1 ≤ N := by exact_mod_cast hm
    rw [hterm]
    have hxm : 0 < x + m := by positivity
    have hle : x + m ≤ |y| := by linarith
    have : (x + m) / ((x + m) ^ 2 + y ^ 2) ≤ 1 / |y| := by
      rw [div_le_div_iff₀ (by positivity) hy0]
      have : y ^ 2 = |y| ^ 2 := (sq_abs y).symm
      nlinarith
    linarith
  have hsum := sum_le_hasSum (Finset.range N) (fun m _ => hnn m) hs
  have hsum2 := Finset.sum_le_sum hlow
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum2
  have hlog := log_succ_le_sum N
  have hNy : (N : ℝ) * (1 / |y|) ≤ 1 := by
    rw [mul_one_div, div_le_one hy0]
    linarith
  have hl : Real.log (|y| - x) ≤ Real.log ((N : ℝ) + 1) :=
    Real.log_le_log (by linarith) hN2.le
  simp only [Complex.add_re, Complex.ofReal_re] at hsum
  linarith

lemma re_digamma_ge {z : ℂ} {X : ℝ} (hx : 0 < z.re) (hX : z.re ≤ X) (hy : X + 2 ≤ |z.im|) :
    Real.log (|z.im| - X - 1) - 2 - Real.eulerMascheroniConstant ≤ (Complex.digamma z).re := by
  have h1 := re_digamma_ge_of_one_le (z := z + 1) (by simp; linarith) (by simp; linarith)
  rw [digamma_add_one hx] at h1
  have him : 2 ≤ |z.im| := by linarith
  have hz : 2 ≤ ‖z‖ := him.trans (Complex.abs_im_le_norm z)
  have h2 : (1 / z).re ≤ 1 := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_div, norm_one, div_le_one (by linarith)]
    linarith
  have h3 : Real.log (|z.im| - X - 1) ≤ Real.log (|z.im| - (z.re + 1)) :=
    Real.log_le_log (by linarith) (by linarith)
  simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, add_zero] at h1
  linarith

end Selberg.Explicit
