module

public import SelbergOrthogonality.Vertical
public import SelbergOrthogonality.Line
public import Mathlib.Analysis.Complex.PhragmenLindelof

@[expose] public section

noncomputable section

open Asymptotics Filter Real Set
open scoped Topology

namespace Selberg.DegreeOne

theorem line_re_im (z : ℂ) : line z.re z.im = z := by
  apply Complex.ext <;> simp [line]

theorem strip_boundary_aux {a b : ℝ} {g : ℂ → ℂ}
    (hgr : ∃ C : ℝ, 0 < C ∧ ∃ D : ℕ, ∀ z : ℂ, a ≤ z.re → z.re ≤ b →
      ‖g z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ D))
    {k : ℕ} (hab : a < b) :
    ∃ c < π / (b - a), ∃ D, (fun z : ℂ => g z / (z - ((a - 1 : ℝ) : ℂ)) ^ k)
      =O[comap (abs ∘ Complex.im) atTop ⊓ 𝓟 (Complex.re ⁻¹' Ioo a b)]
        (fun z => exp (D * exp (c * |z.im|))) := by
  obtain ⟨C, hC, n, hCn⟩ := hgr
  let c := π / (2 * (b - a))
  have hc : 0 < c := by dsimp [c]; positivity
  have hc' : c < π / (b - a) := by
    dsimp [c]
    rw [mul_comm, div_mul_eq_div_div]
    linarith [div_pos pi_pos (sub_pos.mpr hab)]
  let K := 2 + |a| + |b|
  refine ⟨c, hc', 1, isBigO_iff.mpr ⟨1, ?_⟩⟩
  have ht : Tendsto (fun t : ℝ => c * t) atTop atTop :=
    tendsto_id.const_mul_atTop hc
  have hpow := ((isLittleO_pow_exp_atTop (n := n)).const_mul_left
    (C * (K / c) ^ n)).comp_tendsto ht
  have hpoly : ∀ᶠ t : ℝ in atTop, C * (K * t) ^ n ≤ exp (c * t) := by
    filter_upwards [hpow.def zero_lt_one, eventually_ge_atTop (1 : ℝ)] with t h h₁
    have he : C * (K * t) ^ n = (C * (K / c) ^ n) * (c * t) ^ n := by
      rw [mul_assoc, ← mul_pow, ← mul_assoc (K / c), div_mul_cancel₀ _ hc.ne']
    rw [he]
    simpa only [Function.comp_apply, one_mul, norm_of_nonneg (show 0 ≤ (C * (K / c) ^ n) *
      (c * t) ^ n by dsimp [K]; positivity), norm_of_nonneg (exp_pos _).le] using h
  have hte : Tendsto (fun z : ℂ => |z.im|)
      (comap (abs ∘ Complex.im) atTop ⊓ 𝓟 (Complex.re ⁻¹' Ioo a b)) atTop :=
    tendsto_comap.mono_left inf_le_left
  filter_upwards [hte.eventually hpoly, hte.eventually (eventually_ge_atTop (1 : ℝ)),
    (eventually_mem_principal (Complex.re ⁻¹' Ioo a b)).filter_mono inf_le_right] with z h₁ h₂ hz
  have hz' : a < z.re ∧ z.re < b := hz
  have hden : 1 ≤ ‖z - ((a - 1 : ℝ) : ℂ)‖ := by
    apply le_trans _ (Complex.re_le_norm _)
    simp only [Complex.sub_re, Complex.ofReal_re]
    linarith [hz'.1]
  have hn : 1 + ‖z‖ ≤ K * |z.im| := by
    have htotal := Complex.norm_le_abs_re_add_abs_im z
    have habs : |z.re| ≤ |a| + |b| := by
      apply abs_le.mpr
      constructor <;> linarith [hz'.1, hz'.2, neg_abs_le a, le_abs_self b, abs_nonneg a,
        abs_nonneg b]
    dsimp [K]
    nlinarith [mul_nonneg (show 0 ≤ 1 + |a| + |b| by positivity) (sub_nonneg.mpr h₂)]
  rw [norm_div, norm_pow, one_mul, one_mul, norm_of_nonneg (exp_pos _).le]
  calc
    _ ≤ ‖g z‖ := div_le_self (norm_nonneg _) (one_le_pow₀ hden)
    _ ≤ exp (C * (1 + ‖z‖) ^ n) := hCn z hz'.1.le hz'.2.le
    _ ≤ exp (exp (c * |z.im|)) := by
      rw [exp_le_exp]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hn _) hC.le).trans h₁

theorem strip_polynomial {g : ℂ → ℂ} {a b : ℝ} (hab : a < b)
    (hd : DifferentiableOn ℂ g {z : ℂ | a ≤ z.re ∧ z.re ≤ b})
    (hgr : ∃ C : ℝ, 0 < C ∧ ∃ D : ℕ, ∀ z : ℂ, a ≤ z.re → z.re ≤ b →
      ‖g z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ D))
    {k : ℕ} (ha : Upper (fun t => g (line a t)) k) (hb : Upper (fun t => g (line b t)) k) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, a ≤ z.re → z.re ≤ b → ‖g z‖ ≤ C * (1 + |z.im|) ^ k := by
  obtain ⟨A, hA, ha⟩ := ha
  obtain ⟨B, hB, hb⟩ := hb
  let z₀ : ℂ := (a - 1 : ℝ)
  let f := fun z : ℂ => g z / (z - z₀) ^ k
  set S : Set ℂ := {z : ℂ | a ≤ z.re ∧ z.re ≤ b} with hSdef
  have hden {z : ℂ} (hz : a ≤ z.re) : 1 ≤ ‖z - z₀‖ := by
    apply le_trans _ (Complex.re_le_norm _)
    simp only [z₀, Complex.sub_re, Complex.ofReal_re]
    linarith
  have hne {z : ℂ} (hz : a ≤ z.re) : z - z₀ ≠ 0 :=
    norm_pos_iff.mp (zero_lt_one.trans_le (hden hz))
  have hall : DifferentiableOn ℂ f S :=
    hd.div ((differentiable_id.sub (differentiable_const z₀)).pow k).differentiableOn
      fun z hz => pow_ne_zero _ (hne hz.1)
  have hS : IsClosed S :=
    (isClosed_le continuous_const Complex.continuous_re).inter
      (isClosed_le Complex.continuous_re continuous_const)
  have hsub : Complex.re ⁻¹' Ioo a b ⊆ S := fun z hz => ⟨hz.1.le, hz.2.le⟩
  have hf : DiffContOnCl ℂ f (Complex.re ⁻¹' Ioo a b) :=
    ⟨hall.mono hsub, hall.continuousOn.mono (closure_minimal hsub hS)⟩
  have hs {z : ℂ} (hz : a ≤ z.re) : (1 + |z.im|) ^ k ≤ 2 ^ k * ‖z - z₀‖ ^ k := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity) _ _
    have h := Complex.abs_im_le_norm (z - z₀)
    simp only [z₀, Complex.sub_im, Complex.ofReal_im, sub_zero] at h
    linarith [hden hz]
  have hboundary (z : ℂ) (hz : a ≤ z.re) {D : ℝ} (hD : 0 ≤ D)
      (hg' : ‖g z‖ ≤ D * (1 + |z.im|) ^ k) : ‖f z‖ ≤ D * 2 ^ k := by
    unfold f
    rw [norm_div, norm_pow, div_le_iff₀ (by have := hden hz; positivity)]
    exact hg'.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hs hz) hD)
  have ha' (z : ℂ) (hz : z.re = a) : ‖f z‖ ≤ (A + B) * 2 ^ k := by
    apply (hboundary z hz.ge hA.le ?_).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    simpa only [rpow_natCast, ← hz, line_re_im] using ha z.im
  have hb' (z : ℂ) (hz : z.re = b) : ‖f z‖ ≤ (A + B) * 2 ^ k := by
    apply (hboundary z (hz ▸ hab.le) hB.le ?_).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    simpa only [rpow_natCast, ← hz, line_re_im] using hb z.im
  let D := 2 + |a| + |b| + |a - 1|
  refine ⟨(A + B) * 2 ^ k * D ^ k, by dsimp [D]; positivity, fun z hza hzb => ?_⟩
  have h := PhragmenLindelof.vertical_strip hf (strip_boundary_aux (k := k) hgr hab)
    ha' hb' hza hzb
  have h1 : ‖g z‖ ≤ (A + B) * 2 ^ k * ‖z - z₀‖ ^ k := by
    simpa only [f, norm_div, norm_pow,
      div_le_iff₀ (by have := hden hza; positivity : 0 < ‖z - z₀‖ ^ k)] using h
  have h2 : ‖z - z₀‖ ≤ D * (1 + |z.im|) := by
    have hz : |z.re| ≤ |a| + |b| := by
      apply abs_le.mpr
      constructor <;> linarith [neg_abs_le a, le_abs_self b, abs_nonneg a, abs_nonneg b]
    have hn := Complex.norm_le_abs_re_add_abs_im z
    apply (norm_sub_le _ _).trans
    rw [show ‖z₀‖ = |a - 1| by
      change ‖(((a - 1 : ℝ) : ℂ))‖ = |a - 1|
      rw [Complex.norm_real, Real.norm_eq_abs]]
    dsimp [D]
    nlinarith [mul_nonneg (show 0 ≤ 1 + |a| + |b| + |a - 1| by positivity) (abs_nonneg z.im)]
  rw [mul_assoc ((A + B) * 2 ^ k), ← mul_pow]
  exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h2 _)
    (by positivity))

end Selberg.DegreeOne
