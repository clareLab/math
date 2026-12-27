module

public import SelbergOrthogonality.ZeroCount.RvMFE
public import SelbergOrthogonality.GlobalLog
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.Liouville

@[expose] public section

noncomputable section

open Complex Filter Topology Set Metric

namespace Selberg.ZeroCount

variable {a : Coeff} {A : Archimedean} {m : ℕ} {g : ℂ → ℂ}

theorem logTerm_le (b : ℕ → ℕ → ℂ) {z : ℂ} {x : ℝ} (hx : x ≤ z.re) (i : Nat.Primes × ℕ) :
    ‖logTerm b z i‖ ≤ ‖logTerm b (x : ℂ) i‖ := by
  obtain ⟨p, j⟩ := i
  have hp := p.property
  have hpow : (p.val : ℝ) ^ (-z.re) ≤ (p.val : ℝ) ^ (-((x : ℂ)).re) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_lt.le) (by simp; linarith)
  simp only [logTerm, norm_mul, norm_pow, prime_power_norm hp]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hpow _) (norm_nonneg _)

theorem logDeriv_g_bdd (hC : Continuation a A m g) (hE : GlobalEuler a) :
    ∃ K : ℝ, ∀ s : ℂ, 2 ≤ s.re → ‖logDeriv g s‖ ≤ K := by
  obtain ⟨θ, C, b, -, -, -, hs⟩ := hE
  set U : Set ℂ := {z : ℂ | 3 / 2 < z.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  set u : Nat.Primes × ℕ → ℝ := fun i => ‖logTerm b ((3 / 2 : ℝ) : ℂ) i‖ with hudef
  have hu : Summable u := summable_norm_iff.mpr (hs ((3 / 2 : ℝ) : ℂ) (by simp; norm_num)).1
  have hle : ∀ i, ∀ z : ℂ, 3 / 2 ≤ z.re → ‖logTerm b z i‖ ≤ u i := fun i z hz =>
    logTerm_le b hz i
  set L : ℂ → ℂ := fun z => ∑' i, logTerm b z i with hLdef
  have hdiff : DifferentiableOn ℂ L U := by
    refine Complex.differentiableOn_tsum_of_summable_norm hu (fun i => ?_) hUo
      (fun i z hz => hle i z (le_of_lt hz))
    obtain ⟨p, j⟩ := i
    have hp0 : (p.val : ℂ) ≠ 0 := by exact_mod_cast p.property.ne_zero
    intro z _
    unfold logTerm
    refine (DifferentiableAt.const_mul ?_ _).differentiableWithinAt
    exact (differentiableAt_neg_iff.mpr differentiableAt_id |>.const_cpow (.inl hp0)).pow _
  have hLb : ∀ z : ℂ, 3 / 2 ≤ z.re → ‖L z‖ ≤ ∑' i, u i := by
    intro z hz
    have hsn : Summable fun i => ‖logTerm b z i‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => hle i z hz) hu
    exact (norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum (fun i => hle i z hz) hu)
  refine ⟨m + 4 * ∑' i, u i, fun s hs2 => ?_⟩
  have hsU : U ∈ 𝓝 s := hUo.mem_nhds (show 3 / 2 < s.re by linarith)
  have hcl : closedBall s (1 / 4) ⊆ U := by
    intro z hz
    have hd : dist z s ≤ 1 / 4 := hz
    have h1 : |(z - s).re| ≤ 1 / 4 :=
      (Complex.abs_re_le_norm _).trans (by rw [← dist_eq_norm]; exact hd)
    simp only [sub_re] at h1
    show 3 / 2 < z.re
    linarith [(abs_le.mp h1).1]
  have hdc : DiffContOnCl ℂ L (Metric.ball s (1 / 4)) := by
    refine (hdiff.mono ?_).diffContOnCl
    rw [closure_ball s (by norm_num)]
    exact hcl
  have hder : ‖deriv L s‖ ≤ (∑' i, u i) / (1 / 4) :=
    Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num) hdc fun z hz =>
      hLb z (le_of_lt (hcl (sphere_subset_closedBall hz)))
  have hs1 : ∀ z : ℂ, 1 < z.re → z - 1 ≠ 0 := fun z hz h => by
    rw [sub_eq_zero] at h
    rw [h] at hz
    simp at hz
  have hev : g =ᶠ[𝓝 s] fun z => (z - 1) ^ m * Complex.exp (L z) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (1 : ℝ) < s.re by linarith)] with z hz
    have hL := (hC.series z hz).LSeries_eq
    rw [(hs z hz).2] at hL
    have hne := pow_ne_zero m (hs1 z hz)
    rw [show L z = ∑' i, logTerm b z i from rfl, hL]
    field_simp
  have hLd : DifferentiableAt ℂ L s := hdiff.differentiableAt hsU
  have hd : HasDerivAt (fun z => (z - 1) ^ m * Complex.exp (L z))
      ((m : ℂ) * (s - 1) ^ (m - 1) * 1 * Complex.exp (L s) +
        (s - 1) ^ m * (Complex.exp (L s) * deriv L s)) s :=
    (((hasDerivAt_id s).sub_const 1).pow m).mul hLd.hasDerivAt.cexp
  have hne : s - 1 ≠ 0 := hs1 s (by linarith)
  have hlog : logDeriv g s = m / (s - 1) + deriv L s := by
    rw [logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds, hd.deriv]
    have he := Complex.exp_ne_zero (L s)
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · rw [h0]
      simp only [pow_zero, Nat.cast_zero, zero_mul, zero_add, one_mul, zero_div]
      field_simp
    · obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      rw [hk]
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, mul_one]
      field_simp
      ring
  have h1 : 1 ≤ ‖s - 1‖ := le_trans (by simp; linarith) (Complex.re_le_norm (s - 1))
  have hm : ‖(m : ℂ) / (s - 1)‖ ≤ m := by
    rw [norm_div, Complex.norm_natCast]
    exact div_le_self (Nat.cast_nonneg m) h1
  rw [hlog]
  calc ‖(m : ℂ) / (s - 1) + deriv L s‖ ≤ ‖(m : ℂ) / (s - 1)‖ + ‖deriv L s‖ := norm_add_le _ _
    _ ≤ m + 4 * ∑' i, u i := by
        have : (∑' i, u i) / (1 / 4) = 4 * ∑' i, u i := by ring
        linarith

end Selberg.ZeroCount
