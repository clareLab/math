-- Changed for B0111: ported to Lean v4.36.0 and Mathlib fc4f59e5.
module

public import SelbergDefinitions.MainFinish.Signed
public import SelbergOrthogonality.OffLine.Signed
public import SelbergOrthogonality.Recovery.Functional
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter
open scoped Topology

namespace Selberg.MainFinish

def phWin (κ q β : ℝ) (ψ : ℝ → ℝ) (Z x : ℝ) : ℂ :=
  (ψ (x / Z) : ℂ) * phaseUnit (-(κ * x ^ q - β))

theorem phWin_mellin {κ q β Z σ t : ℝ} (hZ : 0 < Z) {ψ : ℝ → ℝ}
    (hsupp : Function.support ψ ⊆ Ioo (1 : ℝ) 2) :
    mellin (phWin κ q β ψ Z) (line σ t) =
      (Z : ℂ) ^ line σ t * (phaseUnit β * oscillationLogIntegral ψ σ q (-(κ * Z ^ q)) t) := by
  let f := phWin κ q β ψ Z
  let s := line σ t
  let T := -(κ * Z ^ q)
  have hscale : mellin f s = (Z : ℂ) ^ s * mellin (fun y => f (Z * y)) s := by
    rw [mellin_comp_mul_left _ _ hZ, smul_eq_mul, ← mul_assoc, ← Complex.cpow_add _ _
      (Complex.ofReal_ne_zero.mpr hZ.ne'), add_neg_cancel, Complex.cpow_zero, one_mul]
  change mellin f s = (Z : ℂ) ^ s * (phaseUnit β * oscillationLogIntegral ψ σ q T t)
  rw [hscale]
  congr 1
  unfold mellin
  rw [← integral_comp_exp]
  let g (u : ℝ) := phaseUnit β *
    ((oscillationLogAmplitude ψ σ u : ℂ) * phaseUnit (oscillationLogPhase q T t u))
  have he (u : ℝ) : exp u • ((exp u : ℂ) ^ (s - 1) • f (Z * exp u)) = g u := by
    have hc : (exp u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (exp_pos u).ne'
    have hexp : (exp u : ℂ) * (exp u : ℂ) ^ (s - 1) =
        (exp (σ * u) : ℂ) * phaseUnit (t * u) := by
      rw [Complex.cpow_def_of_ne_zero hc, ← Complex.ofReal_log (exp_pos u).le, log_exp,
        Complex.ofReal_exp, ← Complex.exp_add, Complex.ofReal_exp, phaseUnit, ← Complex.exp_add]
      congr 1
      unfold s line
      push_cast
      ring
    have hpow : (Z * exp u) ^ q = Z ^ q * exp (q * u) := by
      rw [mul_rpow hZ.le (exp_pos u).le, ← exp_mul, mul_comm u]
    have h1 : phaseUnit (t * u) * phaseUnit (-(κ * (Z ^ q * exp (q * u)) - β)) =
        phaseUnit β * phaseUnit (oscillationLogPhase q T t u) := by
      rw [← phaseUnit_add, ← phaseUnit_add]
      congr 1
      simp only [T, oscillationLogPhase]
      ring
    rw [Complex.real_smul, smul_eq_mul, ← mul_assoc, hexp]
    unfold f phWin g oscillationLogAmplitude
    rw [mul_div_cancel_left₀ _ hZ.ne', hpow, Complex.ofReal_mul]
    linear_combination ((ψ (exp u) : ℂ) * (exp (σ * u) : ℂ)) * h1
  simp_rw [he]
  have hsuppg : Function.support g ⊆ Ioc (0 : ℝ) (log 2) := by
    intro u hu
    have hu' : ψ (exp u) ≠ 0 := by
      intro hv
      apply hu
      simp [g, oscillationLogAmplitude, hv]
    obtain ⟨h₁, h₂⟩ := hsupp hu'
    refine ⟨?_, ?_⟩
    · exact exp_lt_exp.mp (by simpa only [exp_zero] using h₁)
    · exact (exp_lt_exp.mp (by simpa only [exp_log (by norm_num : (0 : ℝ) < 2)] using h₂)).le
  rw [← intervalIntegral.integral_eq_integral_of_support_subset hsuppg]
  unfold g
  rw [intervalIntegral.integral_const_mul]
  rfl

theorem phaseUnit_zero : phaseUnit 0 = 1 := by simp [phaseUnit]

theorem psi_div_eq_zero {ψ : ℝ → ℝ} (hsupp : Function.support ψ ⊆ Ioo (1 : ℝ) 2) {Z x : ℝ}
    (hZ : 0 < Z) (hx : x ∉ Ioo Z (2 * Z)) : ψ (x / Z) = 0 := by
  by_contra h
  obtain ⟨h1, h2⟩ := hsupp h
  apply hx
  rw [lt_div_iff₀ hZ, one_mul] at h1
  rw [div_lt_iff₀ hZ] at h2
  exact ⟨h1, h2⟩

theorem integrableOn_window {g : ℝ → ℂ} {Z : ℝ} (hg : ContinuousOn g (Icc Z (2 * Z)))
    (h0 : ∀ x, x ∉ Ioo Z (2 * Z) → g x = 0) : IntegrableOn g (Ioi 0) :=
  (hg.integrableOn_compact isCompact_Icc).of_forall_sdiff_eq_zero measurableSet_Ioi
    fun x hx => h0 x fun h => hx.2 (Ioo_subset_Icc_self h)

theorem norm_integral_window {g : ℝ → ℂ} {Z B : ℝ} (hZ : 0 < Z)
    (h0 : ∀ x, x ∉ Ioo Z (2 * Z) → g x = 0) (hB : ∀ x ∈ Icc Z (2 * Z), ‖g x‖ ≤ B) :
    ‖∫ x in Ioi 0, g x‖ ≤ B * Z := by
  have hsub : Icc Z (2 * Z) ⊆ Ioi 0 := fun x hx => lt_of_lt_of_le hZ hx.1
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hsub
    fun x hx => h0 x fun h => hx.2 (Ioo_subset_Icc_self h)]
  refine (norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top hB).trans_eq ?_
  rw [Real.volume_real_Icc_of_le (by linarith)]
  ring

theorem recFunctional_signed_lower {d : ℕ} (hd : 5 ≤ d) (L e : ℕ) {ς : ℝ}
    (hς : ς = 1 ∨ ς = -1) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ) (hsupp : tsupport ψ ⊆ Ioo 1 2)
    (hψ0 : ∀ x, 0 ≤ ψ x) {x₀ : ℝ} (hx₀ : ψ x₀ ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ Z : ℝ in atTop, c * Z ^ (1 - tau d) ≤
      recFunctional d L e ς
        (signedWindow d (mainBeta ((d : ℝ) / 2) (twistOscillationShift d L e) ς) ψ Z) := by
  obtain ⟨β, hβ⟩ : ∃ β, β = mainBeta ((d : ℝ) / 2) (twistOscillationShift d L e) ς := ⟨_, rfl⟩
  rw [← hβ]
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = tau d := ⟨_, rfl⟩
  rw [← hτ]
  have hd3 : 3 ≤ d := by omega
  have hdR : (5 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  obtain ⟨q, hqd⟩ : ∃ q : ℝ, q = 2 / d := ⟨_, rfl⟩
  have hq : 0 < q := by rw [hqd]; positivity
  obtain ⟨κ, hκd⟩ : ∃ κ : ℝ, κ = 2 * π * d := ⟨_, rfl⟩
  have hκ : 0 < κ := by rw [hκd]; positivity
  obtain ⟨δ, hδd⟩ : ∃ δ : ℝ, δ = 1 / (4 * ((d : ℝ) / 2)) := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδd]; positivity
  obtain ⟨c, hc, C, hC⟩ := recV_phase hd3 L e hς
  rw [← hβ, ← hτ, ← hδd] at hC
  have hC0 : 0 ≤ C := by
    have h := hC 1 le_rfl
    simp only [one_rpow, mul_one] at h
    exact (abs_nonneg _).trans h
  have hsupp' : Function.support ψ ⊆ Ioo (1 : ℝ) 2 := (subset_tsupport ψ).trans hsupp
  have hψc : Continuous ψ := hψ.continuous
  have hcs : HasCompactSupport ψ :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport ψ) (hsupp.trans Ioo_subset_Icc_self)
  obtain ⟨Mψ, hMψ⟩ := hψc.bounded_above_of_compact_support hcs
  have hMψ0 : 0 ≤ Mψ := (norm_nonneg _).trans (hMψ 0)
  obtain ⟨C₁, hC₁, hosc⟩ := logIntegral_central hψ hsupp (1 - τ) hq
  set A : ℝ → ℝ := oscillationLogAmplitude ψ (1 - τ) with hAdef
  have hA : Continuous A := by
    show Continuous fun u => ψ (exp u) * exp ((1 - τ) * u)
    fun_prop
  have hAsupp : ∀ u, u ∉ Ioo 0 (log 2) → A u = 0 := by
    intro u hu
    simp only [hAdef, oscillationLogAmplitude]
    have : ψ (exp u) = 0 := by
      by_contra h
      obtain ⟨h1, h2⟩ := hsupp' h
      apply hu
      refine ⟨?_, ?_⟩
      · exact exp_lt_exp.mp (by simpa only [exp_zero] using h1)
      · exact exp_lt_exp.mp (by simpa only [exp_log (by norm_num : (0 : ℝ) < 2)] using h2)
    rw [this, zero_mul]
  have hAcs : HasCompactSupport A :=
    HasCompactSupport.intro isCompact_Icc fun u hu => hAsupp u fun h => hu (Ioo_subset_Icc_self h)
  have hA0 : 0 ≤ A := fun u => mul_nonneg (hψ0 _) (exp_pos _).le
  have hx₀pos : 0 < x₀ := by
    have := (hsupp' hx₀).1
    linarith
  have hAx : A (log x₀) ≠ 0 := by
    simp only [hAdef, oscillationLogAmplitude, exp_log hx₀pos]
    exact mul_ne_zero hx₀ (exp_pos _).ne'
  obtain ⟨m₀, hm₀d⟩ : ∃ m₀ : ℝ, m₀ = ∫ u, A u := ⟨_, rfl⟩
  have hm₀ : 0 < m₀ := hm₀d ▸ hA.integral_pos_of_hasCompactSupport_nonneg_nonzero hAcs hA0 hAx
  have hosc0 : oscillationLogIntegral ψ (1 - τ) q 0 0 = (m₀ : ℂ) := by
    unfold oscillationLogIntegral
    simp only [oscillationLogPhase, zero_mul, add_zero, phaseUnit_zero, mul_one]
    rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_eq_integral_of_support_subset
      (fun u hu => Ioo_subset_Ioc_self (by_contra fun h => hu (hAsupp u h))), hm₀d]
  have hlim : Tendsto (fun Z : ℝ => c / 2 * C₁ / √(κ * Z ^ q) + C * Mψ * Z ^ (-δ)) atTop
      (𝓝 0) := by
    have h1 : Tendsto (fun Z : ℝ => √(κ * Z ^ q)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp ((tendsto_rpow_atTop hq).const_mul_atTop hκ)
    have h2 := (tendsto_rpow_neg_atTop hδ).const_mul (C * Mψ)
    rw [mul_zero] at h2
    simpa using (tendsto_const_nhds.div_atTop h1).add h2
  have hev := hlim.eventually (gt_mem_nhds (show (0 : ℝ) < c * m₀ / 4 by positivity))
  refine ⟨c * m₀ / 4, by positivity, ?_⟩
  filter_upwards [hev, eventually_ge_atTop 1] with Z hZe hZ1
  have hZ : 0 < Z := by linarith
  set s : ℂ := line (1 - τ) 0 with hs
  have hs1 : s - 1 = ((-τ : ℝ) : ℂ) := by
    rw [hs]
    unfold line
    push_cast
    ring
  have hZs : (Z : ℂ) ^ s = ((Z ^ (1 - τ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow hZ.le, hs]
    unfold line
    push_cast
    ring_nf
  set f := signedWindow (d : ℝ) β ψ Z with hf
  set E : ℝ → ℝ := fun x => recV d L e ς x - c * x ^ (-τ) * cos (π * d * x ^ q - β) with hEd
  have hrpow : Continuous fun x : ℝ => x ^ q := Real.continuous_rpow_const hq.le
  have hfc : Continuous f := by
    have : Continuous fun x : ℝ => x ^ (2 / (d : ℝ)) := Real.continuous_rpow_const (by positivity)
    show Continuous fun x : ℝ => (ψ (x / Z) : ℂ) *
      Complex.exp (((-(π * (d : ℝ) * x ^ (2 / (d : ℝ)) - β)) : ℝ) * Complex.I)
    fun_prop
  have hwc (κ' β' : ℝ) : Continuous (phWin κ' q β' ψ Z) := by
    show Continuous fun x : ℝ => (ψ (x / Z) : ℂ) *
      Complex.exp (((-(κ' * x ^ q - β')) : ℝ) * Complex.I)
    fun_prop
  have hf0 : ∀ x, x ∉ Ioo Z (2 * Z) → f x = 0 := by
    intro x hx
    simp [hf, signedWindow, psi_div_eq_zero hsupp' hZ hx]
  have hw0 (κ' β' : ℝ) : ∀ x, x ∉ Ioo Z (2 * Z) → phWin κ' q β' ψ Z x = 0 := by
    intro x hx
    simp [phWin, psi_div_eq_zero hsupp' hZ hx]
  have hsub : Icc Z (2 * Z) ⊆ Ioi 0 := fun x hx => lt_of_lt_of_le hZ hx.1
  have hcp : ContinuousOn (fun x : ℝ => (x : ℂ) ^ (s - 1)) (Icc Z (2 * Z)) := fun x hx =>
    (Complex.continuousAt_ofReal_cpow_const x _ (Or.inr (lt_of_lt_of_le hZ hx.1).ne')).continuousWithinAt
  have hVc : ContinuousOn (recV d L e ς) (Icc Z (2 * Z)) :=
    (recV_continuousOn hd3 L e ς).mono hsub
  have hEc : ContinuousOn E (Icc Z (2 * Z)) := by
    refine hVc.sub ((continuousOn_const.mul (continuousOn_id.rpow_const fun x (hx : x ∈ Icc Z (2 * Z)) =>
      Or.inl (lt_of_lt_of_le hZ hx.1).ne')).mul ?_)
    exact (continuous_cos.comp ((continuous_const.mul hrpow).sub continuous_const)).continuousOn
  have hIA : IntegrableOn (fun x : ℝ => (c / 2 : ℂ) * ((x : ℂ) ^ (s - 1) • phWin 0 q 0 ψ Z x))
      (Ioi 0) :=
    integrableOn_window (continuousOn_const.mul (hcp.smul (hwc 0 0).continuousOn))
      fun x hx => by rw [hw0 0 0 x hx, smul_zero, mul_zero]
  have hIB : IntegrableOn
      (fun x : ℝ => (c / 2 : ℂ) * ((x : ℂ) ^ (s - 1) • phWin κ q (2 * β) ψ Z x)) (Ioi 0) :=
    integrableOn_window (continuousOn_const.mul (hcp.smul (hwc κ (2 * β)).continuousOn))
      fun x hx => by rw [hw0 κ (2 * β) x hx, smul_zero, mul_zero]
  have hIE : IntegrableOn (fun x : ℝ => (E x : ℂ) * f x) (Ioi 0) :=
    integrableOn_window ((Complex.continuous_ofReal.comp_continuousOn hEc).mul hfc.continuousOn)
      fun x hx => by rw [hf0 x hx, mul_zero]
  have hpt : ∀ x ∈ Ioi (0 : ℝ), (recV d L e ς x : ℂ) * f x =
      (c / 2 : ℂ) * ((x : ℂ) ^ (s - 1) • phWin 0 q 0 ψ Z x) +
      (c / 2 : ℂ) * ((x : ℂ) ^ (s - 1) • phWin κ q (2 * β) ψ Z x) + (E x : ℂ) * f x := by
    intro x hx
    have hx0 : 0 < x := hx
    rw [hs1, ← Complex.ofReal_cpow hx0.le]
    set P := phaseUnit (-(π * d * x ^ q - β))
    set U := phaseUnit (π * d * x ^ q - β)
    have h1 : U * P = 1 := by
      rw [← phaseUnit_add, add_neg_cancel, phaseUnit_zero]
    have h2 : P * P = phaseUnit (-(κ * x ^ q - 2 * β)) := by
      rw [← phaseUnit_add, hκd]
      congr 1
      ring
    have hcos : (cos (π * d * x ^ q - β) : ℂ) = (U + P) / 2 := phaseUnit_cos _
    have hfx : f x = (ψ (x / Z) : ℂ) * P := by
      simp only [hf, signedWindow, P, phaseUnit, hqd]
    rw [hfx]
    simp only [phWin, smul_eq_mul, hEd, zero_mul, sub_zero, neg_zero, phaseUnit_zero, mul_one]
    push_cast at hcos ⊢
    linear_combination ((c : ℂ) * ((x ^ (-τ) : ℝ) : ℂ) * (ψ (x / Z) : ℂ) * P) * hcos +
      ((c : ℂ) / 2 * ((x ^ (-τ) : ℝ) : ℂ) * (ψ (x / Z) : ℂ)) * h1 +
      ((c : ℂ) / 2 * ((x ^ (-τ) : ℝ) : ℂ) * (ψ (x / Z) : ℂ)) * h2
  have hint : ∫ x in Ioi 0, (recV d L e ς x : ℂ) * f x =
      (c / 2 : ℂ) * mellin (phWin 0 q 0 ψ Z) s + (c / 2 : ℂ) * mellin (phWin κ q (2 * β) ψ Z) s +
        ∫ x in Ioi 0, (E x : ℂ) * f x := by
    have hAB : IntegrableOn (fun x : ℝ => (c / 2 : ℂ) * ((x : ℂ) ^ (s - 1) • phWin 0 q 0 ψ Z x) +
        (c / 2 : ℂ) * ((x : ℂ) ^ (s - 1) • phWin κ q (2 * β) ψ Z x)) (Ioi 0) := hIA.add hIB
    rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_add hAB hIE,
      integral_add hIA hIB, integral_const_mul, integral_const_mul]
    rfl
  have hmA : mellin (phWin 0 q 0 ψ Z) s = ((Z ^ (1 - τ) * m₀ : ℝ) : ℂ) := by
    rw [hs, phWin_mellin hZ hsupp', ← hs, hZs, zero_mul, neg_zero, hosc0, phaseUnit_zero, one_mul]
    push_cast
    ring
  have hmB : ‖mellin (phWin κ q (2 * β) ψ Z) s‖ ≤ Z ^ (1 - τ) * (C₁ / √(κ * Z ^ q)) := by
    rw [hs, phWin_mellin hZ hsupp', ← hs, hZs, norm_mul, norm_mul, phaseUnit_norm, one_mul,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hT : -(κ * Z ^ q) ≠ 0 := neg_ne_zero.mpr (by positivity)
    refine (hosc _ _ hT).trans_eq ?_
    rw [abs_neg, abs_of_pos (by positivity)]
  have hmE : ‖∫ x in Ioi 0, (E x : ℂ) * f x‖ ≤ C * Mψ * Z ^ (-τ - δ) * Z := by
    refine norm_integral_window hZ (fun x hx => by rw [hf0 x hx, mul_zero]) fun x hx => ?_
    have hx0 : 0 < x := lt_of_lt_of_le hZ hx.1
    have hx1 : 1 ≤ x := le_trans hZ1 hx.1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hfx : ‖f x‖ ≤ Mψ := by
      simp only [hf, signedWindow, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I,
        mul_one]
      exact hMψ _
    have hEx : |E x| ≤ C * x ^ (-τ - δ) := by
      have h := hC x hx1
      have harg : 2 * π * ((d : ℝ) / 2) * x ^ ((d : ℝ) / 2)⁻¹ - β = π * d * x ^ q - β := by
        rw [inv_div, hqd]
        ring
      rw [harg] at h
      exact h
    have hxZ : x ^ (-τ - δ) ≤ Z ^ (-τ - δ) := by
      have hτ0 : 0 < τ := hτ ▸ recTau_pos (by omega)
      exact Real.rpow_le_rpow_of_nonpos hZ hx.1 (by linarith)
    calc |E x| * ‖f x‖ ≤ (C * x ^ (-τ - δ)) * Mψ :=
          mul_le_mul hEx hfx (norm_nonneg _) (by positivity)
      _ ≤ (C * Z ^ (-τ - δ)) * Mψ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxZ hC0) hMψ0
      _ = C * Mψ * Z ^ (-τ - δ) := by ring
  unfold recFunctional
  rw [hint, Complex.add_re, Complex.add_re, hmA]
  have hre1 : ((c / 2 : ℂ) * ((Z ^ (1 - τ) * m₀ : ℝ) : ℂ)).re = c / 2 * (Z ^ (1 - τ) * m₀) := by
    rw [show (c / 2 : ℂ) = ((c / 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_mul,
      Complex.ofReal_re]
  have hre2 : -(c / 2 * (Z ^ (1 - τ) * (C₁ / √(κ * Z ^ q)))) ≤
      ((c / 2 : ℂ) * mellin (phWin κ q (2 * β) ψ Z) s).re := by
    have h := Complex.abs_re_le_norm ((c / 2 : ℂ) * mellin (phWin κ q (2 * β) ψ Z) s)
    rw [norm_mul, show ‖(c / 2 : ℂ)‖ = c / 2 by
      rw [show (c / 2 : ℂ) = ((c / 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]] at h
    have := mul_le_mul_of_nonneg_left hmB (by positivity : (0 : ℝ) ≤ c / 2)
    linarith [neg_abs_le ((c / 2 : ℂ) * mellin (phWin κ q (2 * β) ψ Z) s).re]
  have hre3 : -(C * Mψ * Z ^ (-τ - δ) * Z) ≤ (∫ x in Ioi 0, (E x : ℂ) * f x).re := by
    have h := Complex.abs_re_le_norm (∫ x in Ioi 0, (E x : ℂ) * f x)
    linarith [neg_abs_le (∫ x in Ioi 0, (E x : ℂ) * f x).re]
  rw [hre1]
  have hZpow : Z ^ (-τ - δ) * Z = Z ^ (1 - τ) * Z ^ (-δ) := by
    calc Z ^ (-τ - δ) * Z = Z ^ (-τ - δ) * Z ^ (1 : ℝ) := by rw [rpow_one]
      _ = Z ^ (1 - τ) * Z ^ (-δ) := by
        rw [← rpow_add hZ, ← rpow_add hZ]
        ring_nf
  have hZ1τ : 0 < Z ^ (1 - τ) := by positivity
  have hkey : c / 2 * C₁ / √(κ * Z ^ q) + C * Mψ * Z ^ (-δ) < c * m₀ / 4 := hZe
  have : c / 2 * (Z ^ (1 - τ) * (C₁ / √(κ * Z ^ q))) + C * Mψ * Z ^ (-τ - δ) * Z
      = Z ^ (1 - τ) * (c / 2 * C₁ / √(κ * Z ^ q) + C * Mψ * Z ^ (-δ)) := by
    rw [mul_assoc (C * Mψ), hZpow]
    ring
  nlinarith [mul_lt_mul_of_pos_left hkey hZ1τ]

theorem oscPsi_contDiff (n : ℕ) : ContDiff ℝ n oscPsi := oscBump.contDiff

theorem oscPsi_tsupport : tsupport oscPsi ⊆ Ioo 1 2 := by
  intro x hx
  have hr : oscBump.rOut = 1 / 4 := rfl
  have hx' : x ∈ Metric.closedBall (3 / 2 : ℝ) oscBump.rOut := by
    rw [← oscBump.tsupport_eq]
    exact hx
  rw [Real.closedBall_eq_Icc, hr] at hx'
  obtain ⟨h1, h2⟩ := hx'
  exact ⟨by linarith, by linarith⟩

theorem oscPsi_nonneg (x : ℝ) : 0 ≤ oscPsi x := oscBump.nonneg

theorem oscPsi_center : oscPsi (3 / 2) = 1 :=
  oscBump.one_of_mem_closedBall (Metric.mem_closedBall_self (by
    show (0 : ℝ) ≤ 1 / 8
    norm_num))

theorem recFunctional_signedWindowSign (sgn : Bool) (d L e : ℕ) (ς β : ℝ)
    (ψ : ℝ → ℝ) (Z : ℝ) :
    recFunctional d L e ς (signedWindowSign sgn d β ψ Z) =
      recFunctional d L e ς (signedWindow d β ψ Z) := by
  cases sgn
  · unfold recFunctional
    simp only [signedWindowSign_false]
    rw [← Complex.conj_re (∫ x in Ioi 0, (recV d L e ς x : ℂ) * signedWindow d β ψ Z x),
      ← integral_conj]
    simp only [map_mul, Complex.conj_ofReal]
  · rfl

theorem signedMeanSign_of_error (sgn : Bool) {a : Coeff} {d : ℕ} (hd : 5 ≤ d) (L e : ℕ) {ς : ℝ}
    (hς : ς = 1 ∨ ς = -1) {ψ : ℝ → ℝ} (hψ : ∀ n : ℕ, ContDiff ℝ n ψ)
    (hsupp : tsupport ψ ⊆ Ioo 1 2) (hψ0 : ∀ x, 0 ≤ ψ x) {x₀ : ℝ} (hx₀ : ψ x₀ ≠ 0)
    {ϖ C : ℝ} (hϖ : tau d < ϖ)
    (herr : ∀ᶠ Z : ℝ in atTop,
      |(∑' n : ℕ, a n * signedWindowSign sgn d
          (mainBeta ((d : ℝ) / 2) (twistOscillationShift d L e) ς) ψ Z n).re -
        recFunctional d L e ς
          (signedWindowSign sgn d (mainBeta ((d : ℝ) / 2) (twistOscillationShift d L e) ς) ψ Z)| ≤
        C * Z ^ (1 - ϖ)) :
    SignedMeanSign sgn a d (tau d) := by
  obtain ⟨c, hc, hlow⟩ := recFunctional_signed_lower hd L e hς (hψ 2) hsupp hψ0 hx₀
  set τ := tau d
  refine ⟨ψ, mainBeta ((d : ℝ) / 2) (twistOscillationShift d L e) ς, c / 2, hψ, hsupp,
    by positivity, ?_⟩
  have hlim : Tendsto (fun Z : ℝ => C * Z ^ (-(ϖ - τ))) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (show 0 < ϖ - τ by linarith)).const_mul C
    rwa [mul_zero] at h
  filter_upwards [hlow, herr, hlim.eventually (gt_mem_nhds (half_pos hc)),
    eventually_gt_atTop 0] with Z h1 h2 h3 hZ
  have hsplit : C * Z ^ (1 - ϖ) = C * Z ^ (-(ϖ - τ)) * Z ^ (1 - τ) := by
    rw [mul_assoc, ← rpow_add hZ]
    congr 2
    ring
  have hpos : 0 < Z ^ (1 - τ) := rpow_pos_of_pos hZ _
  have h4 : C * Z ^ (-(ϖ - τ)) * Z ^ (1 - τ) ≤ c / 2 * Z ^ (1 - τ) :=
    mul_le_mul_of_nonneg_right h3.le hpos.le
  rw [recFunctional_signedWindowSign] at h2
  have h5 := (abs_le.mp h2).1
  linarith
theorem signedMean_of_error {a : Coeff} {d : ℕ} (hd : 5 ≤ d) (L e : ℕ) {ς : ℝ}
    (hς : ς = 1 ∨ ς = -1) {ψ : ℝ → ℝ} (hψ : ∀ n : ℕ, ContDiff ℝ n ψ)
    (hsupp : tsupport ψ ⊆ Ioo 1 2) (hψ0 : ∀ x, 0 ≤ ψ x) {x₀ : ℝ} (hx₀ : ψ x₀ ≠ 0)
    {ϖ C : ℝ} (hϖ : tau d < ϖ)
    (herr : ∀ᶠ Z : ℝ in atTop,
      |(∑' n : ℕ, a n * signedWindow d
          (mainBeta ((d : ℝ) / 2) (twistOscillationShift d L e) ς) ψ Z n).re -
        recFunctional d L e ς
          (signedWindow d (mainBeta ((d : ℝ) / 2) (twistOscillationShift d L e) ς) ψ Z)| ≤
        C * Z ^ (1 - ϖ)) :
    SignedMean a d (tau d) := by
  exact signedMeanSign_of_error true hd L e hς hψ hsupp hψ0 hx₀ hϖ herr

end Selberg.MainFinish
