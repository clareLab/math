module

public import B0159.Construction
public import SelbergOrthogonality.ZeroCount.RvMXi

@[expose] public section

noncomputable section

namespace B0159

open Complex Filter Topology B0072 Selberg Selberg.Explicit Selberg.ZeroCount
open scoped ArithmeticFunction.zeta

def fixedFactor (s : ℂ) : ℂ := (2 * riemannXi s) ^ 2

theorem riemannXi_zero : riemannXi 0 = 1 / 2 := by simp [riemannXi]

theorem differentiable_fixedFactor : Differentiable ℂ fixedFactor :=
  ((differentiable_const _).mul differentiable_riemannXi).pow 2

theorem fixedFactor_zero : fixedFactor 0 = 1 := by
  rw [fixedFactor, riemannXi_zero]
  norm_num

theorem zetaEuler : GlobalEuler (ζ : ArithmeticFunction ℂ) :=
  (hasEulerProduct_iff _).mp selbergClass_zeta.2.2.1

theorem xi_zeta_eq : xi zetaGammaFactor 1 zetaMulSubOne = fun s => 2 * riemannXi s := by
  refine entire_identity (xi_differentiable zeta_continuation)
    ((differentiable_const _).mul differentiable_riemannXi) (z := 2) ?_
  have hU : {s : ℂ | 1 < s.re} ∈ 𝓝 (2 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  filter_upwards [hU] with s hs
  have hs0 : 0 < s.re := by linarith
  have h0 : s ≠ 0 := fun e => by rw [e] at hs0; simp at hs0
  have h1 : s ≠ 1 := ne_one_of_re_ne hs.ne'
  rw [xi_eq_of_re_pos hs0, xiR, zetaGammaFactor_factor, zetaMulSubOne_eq h1,
    two_mul_riemannXi h0 h1, ← riemannZeta_mul_Gammaℝ hs0]
  ring

theorem re_eq_half_of_riemannXi_eq_zero {s : ℂ} (hs : riemannXi s = 0) : s.re = 1 / 2 := by
  have hX : xi zetaGammaFactor 1 zetaMulSubOne s = 0 := by
    rw [xi_zeta_eq]
    simp only [hs, mul_zero]
  obtain ⟨hr0, hr1⟩ := xi_zero_re zeta_continuation zetaEuler hX
  have h0 : s ≠ 0 := fun e => by rw [e, riemannXi_zero] at hs; norm_num at hs
  have h1 : s ≠ 1 := fun e => by rw [e, riemannXi_one] at hs; norm_num at hs
  have hΛ : completedRiemannZeta s = 0 := by
    have e := two_mul_riemannXi h0 h1
    rw [hs, mul_zero] at e
    rcases mul_eq_zero.mp e.symm with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h h0
      · exact absurd (sub_eq_zero.mp h) h1
    · exact h
  rcases hr0.lt_or_eq with hpos | hzero
  · have hz : riemannZeta s = 0 := by
      rw [← riemannZeta_mul_Gammaℝ hpos] at hΛ
      exact (mul_eq_zero.mp hΛ).resolve_left (Gammaℝ_ne_zero_of_re_pos hpos)
    have hlt : s.re < 1 := by
      by_contra hle
      push Not at hle
      exact riemannZeta_ne_zero_of_one_le_re hle hz
    exact B0095.re_eq_half_of_strip hz hpos hlt
  · exfalso
    have hre : (1 - s).re = 1 := by simp [← hzero]
    have hΛ' : completedRiemannZeta (1 - s) = 0 := by rw [completedRiemannZeta_one_sub, hΛ]
    rw [← riemannZeta_mul_Gammaℝ (by linarith)] at hΛ'
    have hz := (mul_eq_zero.mp hΛ').resolve_left (Gammaℝ_ne_zero_of_re_pos (by linarith))
    exact riemannZeta_ne_zero_of_one_le_re (by linarith) hz

theorem re_eq_half_of_fixedFactor_eq_zero {s : ℂ} (hs : fixedFactor s = 0) : s.re = 1 / 2 := by
  have h := (pow_eq_zero_iff two_ne_zero).mp hs
  exact re_eq_half_of_riemannXi_eq_zero ((mul_eq_zero.mp h).resolve_left two_ne_zero)

theorem analyticOrderNatAt_sq {f : ℂ → ℂ} (hf : Differentiable ℂ f) (ρ : ℂ) :
    analyticOrderNatAt (fun s => f s ^ 2) ρ = 2 * analyticOrderNatAt f ρ := by
  have e : (fun s => f s ^ 2) = f ^ 2 := rfl
  rw [e, analyticOrderNatAt, analyticOrderAt_pow (hf.analyticAt ρ), nsmul_eq_mul,
    ENat.toNat_mul]
  rfl

theorem zerosIn_sq {f : ℂ → ℂ} (hf : Differentiable ℂ f) (t₀ U : ℝ) :
    zerosIn (fun s => f s ^ 2) t₀ U = 2 * zerosIn f t₀ U := by
  unfold zerosIn
  rw [mul_finsum]
  refine finsum_congr fun ρ => ?_
  simp only [finsum_eq_if, pow_eq_zero_iff two_ne_zero, analyticOrderNatAt_sq hf ρ]
  split_ifs <;> simp

theorem fixedFactor_eq : fixedFactor = fun s => xi zetaGammaFactor 1 zetaMulSubOne s ^ 2 := by
  rw [xi_zeta_eq]
  rfl

theorem htop_zetaGammaFactor : htop zetaGammaFactor = 0 := by
  simp [htop, zetaGammaFactor]

theorem zerosIn_xi_zeta {t₀ U : ℝ} (ht : 0 < t₀) :
    zerosIn (xi zetaGammaFactor 1 zetaMulSubOne) t₀ U = zerosIn zetaMulSubOne t₀ U :=
  zerosIn_congr fun ρ hρ => by
    have hρ' : htop zetaGammaFactor < ρ.im := by rw [htop_zetaGammaFactor]; linarith
    exact ⟨xi_zero_iff_im zeta_continuation hρ', orderNat_xi_im zeta_continuation hρ'⟩

theorem fixedFactor_rvm : ∃ C₀ T₁ : ℝ, ∀ t₀ U : ℝ, T₁ ≤ t₀ → 1 ≤ U → U ≤ t₀ →
    zerosIn fixedFactor t₀ U ≤ 2 / (2 * Real.pi) * U * Real.log t₀ + C₀ * (U + Real.log t₀) := by
  obtain ⟨C, T₀, h⟩ := zeta_continuation.rvm zeta_one zetaEuler
  rw [zetaGammaFactor_degree] at h
  refine ⟨2 * C, max T₀ 1, fun t₀ U ht hU hUt => ?_⟩
  have ht1 : 1 ≤ t₀ := le_trans (le_max_right _ _) ht
  have hb := (abs_sub_le_iff.mp (h t₀ U (le_trans (le_max_left _ _) ht) hU hUt)).1
  rw [fixedFactor_eq, zerosIn_sq (xi_differentiable zeta_continuation),
    zerosIn_xi_zeta (by linarith)]
  have e : 2 / (2 * Real.pi) * U * Real.log t₀ = 2 * (1 / (2 * Real.pi) * U * Real.log t₀) := by
    ring
  rw [e]
  linarith

theorem fixedFactor_count : ∃ C : ℝ, ∀ t : ℝ, 1 ≤ t →
    zerosIn fixedFactor (-t) (2 * t) ≤ C * t * Real.log (2 + t) := by
  have hC := zeta_continuation
  obtain ⟨K, hK⟩ := count_of (xi_differentiable hC)
    (xi_ne_zero_of_one_lt hC zetaEuler (s := 2) (by norm_num))
    (fun _ hs => xi_zero_re hC zetaEuler hs) (hC.xi_window zeta_one zetaEuler)
  refine ⟨2 * K, fun t ht => ?_⟩
  rw [fixedFactor_eq, zerosIn_sq (xi_differentiable hC)]
  have := hK t ht
  linarith

theorem fixedFactor_summable : Summable fun ρ : {ρ : ℂ // fixedFactor ρ = 0} =>
    (analyticOrderNatAt fixedFactor ρ.1 : ℝ) / (1 + |ρ.1.im|) ^ 2 := by
  have hC := zeta_continuation
  have hs := hC.xi_summ zeta_one zetaEuler
  have hz : ∀ ρ, fixedFactor ρ = 0 ↔ xi zetaGammaFactor 1 zetaMulSubOne ρ = 0 := fun ρ => by
    rw [fixedFactor_eq]
    exact pow_eq_zero_iff two_ne_zero
  have hord : ∀ z, analyticOrderNatAt fixedFactor z =
      2 * analyticOrderNatAt (xi zetaGammaFactor 1 zetaMulSubOne) z := fun z => by
    rw [fixedFactor_eq, analyticOrderNatAt_sq (xi_differentiable hC)]
  refine (((Equiv.subtypeEquivRight hz).summable_iff.mpr hs).mul_left 2).congr fun ρ => ?_
  simp only [Function.comp_apply, Equiv.subtypeEquivRight_apply_coe, hord]
  push_cast
  ring

theorem analyticOrderNatAt_fixedFactor (ρ : ℂ) :
    analyticOrderNatAt fixedFactor ρ = 2 * analyticOrderNatAt riemannXi ρ := by
  have e : fixedFactor = fun s => (2 * riemannXi s) ^ 2 := rfl
  rw [e, analyticOrderNatAt_sq (f := fun s => 2 * riemannXi s)
    (differentiable_riemannXi.const_mul 2)]
  congr 1
  simp only [analyticOrderNatAt]
  rw [analyticOrderAt_fun_mul analyticAt_const (differentiable_riemannXi.analyticAt ρ),
    (analyticAt_const.analyticOrderAt_eq_zero).mpr two_ne_zero, zero_add]

theorem analyticOrderNatAt_riemannXi {ρ : ℂ} (h0 : 0 < ρ.re) (h1 : ρ ≠ 1) :
    analyticOrderNatAt riemannXi ρ = analyticOrderNatAt riemannZeta ρ := by
  have hρ0 : ρ ≠ 0 := fun e => by rw [e] at h0; simp at h0
  set u : ℂ → ℂ := fun s => s * (s - 1) * Gammaℝ s / 2 with hu
  have hU : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const continuous_re
  have hua : AnalyticAt ℂ u ρ := by
    have hd : DifferentiableOn ℂ u {s | 0 < s.re} := fun s hs =>
      (((differentiableAt_id.mul (differentiableAt_id.sub_const 1)).mul
        (differentiableAt_Gammaℝ hs)).div_const 2).differentiableWithinAt
    exact hd.analyticAt (hU.mem_nhds h0)
  have hu0 : u ρ ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero hρ0 (sub_ne_zero.mpr h1))
    (Gammaℝ_ne_zero_of_re_pos h0)) two_ne_zero
  have hz : AnalyticAt ℂ riemannZeta ρ :=
    analyticOn_riemannZeta ρ (Set.mem_compl_singleton_iff.mpr h1)
  have he : riemannXi =ᶠ[𝓝 ρ] u * riemannZeta := by
    filter_upwards [hU.mem_nhds h0, eventually_ne_nhds h1, eventually_ne_nhds hρ0]
      with s hs hs1 hs0
    have e := two_mul_riemannXi hs0 hs1
    rw [← riemannZeta_mul_Gammaℝ hs] at e
    simp only [Pi.mul_apply, hu]
    linear_combination e / 2
  simp only [analyticOrderNatAt]
  rw [analyticOrderAt_congr he, analyticOrderAt_mul hua hz, hua.analyticOrderAt_eq_zero.2 hu0,
    zero_add]

end B0159
