module

public import B0072.Basic
public import SelbergOrthogonality.Factorization.Dirichlet
public import SelbergOrthogonality.MellinGrowth
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp

@[expose] public section

noncomputable section

namespace B0072

open Complex HurwitzZeta Real Set Filter
open scoped ComplexConjugate ArithmeticFunction.zeta

theorem quadraticGrowth_id : Selberg.QuadraticGrowth fun z : ℂ => z := by
  refine ⟨1, one_pos, fun z => ?_⟩
  have h := Real.add_one_le_exp ‖z‖
  have h' : ‖z‖ + 1 ≤ 1 * (1 + ‖z‖) ^ 2 := by nlinarith [norm_nonneg z]
  exact (by linarith : ‖z‖ ≤ Real.exp ‖z‖).trans (Real.exp_le_exp.mpr (by linarith))

theorem f_modif_eq {t : ℝ} (ht : 1 < t) :
    (hurwitzEvenFEPair 0).f_modif t = ((evenKernel 0 t - 1 : ℝ) : ℂ) := by
  simp [WeakFEPair.f_modif, hurwitzEvenFEPair, ht, not_lt.mpr ht.le]

theorem f_modif_one : (hurwitzEvenFEPair 0).f_modif 1 = 0 := by
  simp [WeakFEPair.f_modif]

theorem g_modif_eq_f_modif : (hurwitzEvenFEPair 0).g_modif = (hurwitzEvenFEPair 0).f_modif := by
  conv_rhs => rw [← hurwitzEvenFEPair_zero_symm]
  rfl

theorem expDecay_f_modif : Selberg.ExpDecay (hurwitzEvenFEPair 0).f_modif := by
  obtain ⟨b, C, hb, hC, h⟩ := Selberg.expDecay_of_bigO (f := fun t => evenKernel 0 t - 1)
    ((continuousOn_evenKernel 0).sub continuousOn_const)
    (by simpa using isBigO_atTop_evenKernel_sub 0)
  refine ⟨b, C, hb, hC, fun t ht => ?_⟩
  rcases ht.lt_or_eq with ht | rfl
  · rw [f_modif_eq ht]
    exact h t ht.le
  · rw [f_modif_one, norm_zero]
    positivity

theorem quadraticGrowth_completedRiemannZeta₀ :
    Selberg.QuadraticGrowth completedRiemannZeta₀ := by
  have hm : Selberg.QuadraticGrowth (mellin (hurwitzEvenFEPair 0).f_modif) := by
    refine Selberg.mellin_growth_of_pair (g := (hurwitzEvenFEPair 0).f_modif) (k := 1 / 2)
      one_half_pos (fun t ht => ?_) expDecay_f_modif expDecay_f_modif
    have hε : (hurwitzEvenFEPair 0).ε = 1 := rfl
    have hk : (hurwitzEvenFEPair 0).k = 1 / 2 := rfl
    rw [(hurwitzEvenFEPair 0).hf_modif_FE t ht, g_modif_eq_f_modif, norm_smul, norm_mul, hε, hk,
      norm_one, one_mul, norm_real, Real.norm_of_nonneg (rpow_nonneg ht.le _)]
  have := (Selberg.qg_affine hm (1 / 2) 0).mul (Selberg.qg_const (1 / 2 : ℂ))
  convert this using 1
  funext s
  rw [completedRiemannZeta₀, completedHurwitzZetaEven₀, WeakFEPair.Λ₀,
    show (1 / 2 : ℂ) * s + 0 = s / 2 by ring, div_eq_mul_inv]
  norm_num

def zetaGammaFactor : Selberg.Archimedean :=
  ⟨π ^ (-(1 / 2 : ℝ)), rpow_pos_of_pos pi_pos _, 1, fun _ => 1 / 2, fun _ => 0,
    fun _ => by norm_num, fun _ => by simp, 1, by simp⟩

theorem zetaGammaFactor_factor (s : ℂ) : zetaGammaFactor.factor s = Gammaℝ s := by
  change ((π ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) ^ s * ∏ _j : Fin 1,
    Complex.Gamma (((1 / 2 : ℝ) : ℂ) * s + 0) = _
  rw [Fin.prod_univ_one, Gammaℝ_def, ← cpow_mul_ofReal_nonneg pi_pos.le]
  push_cast
  ring_nf

theorem zetaGammaFactor_degree : zetaGammaFactor.degree = 1 := by
  change 2 * ∑ _j : Fin 1, (1 / 2 : ℝ) = 1
  simp

def zetaMulSubOne (s : ℂ) : ℂ :=
  ((s - 1) * (s * completedRiemannZeta₀ s - 1) + s) * (π : ℂ) ^ (s / 2) *
    (Complex.Gamma (s / 2 + 1))⁻¹ / 2

theorem differentiable_zetaMulSubOne : Differentiable ℂ zetaMulSubOne := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr pi_ne_zero
  have hG : Differentiable ℂ fun s : ℂ => (Complex.Gamma (s / 2 + 1))⁻¹ :=
    differentiable_one_div_Gamma.comp (f := fun s : ℂ => s / 2 + 1) (by fun_prop)
  unfold zetaMulSubOne
  have := differentiable_completedZeta₀
  have hc : Differentiable ℂ fun s : ℂ => (π : ℂ) ^ (s / 2) :=
    (differentiable_id.div_const 2).const_cpow (.inl hπ)
  fun_prop

theorem zetaMulSubOne_eq {s : ℂ} (hs : s ≠ 1) : zetaMulSubOne s = (s - 1) * riemannZeta s := by
  have h1 : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs)
  have h1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  have hc : (π : ℂ) ^ (s / 2) ≠ 0 := cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr pi_ne_zero))
  have hπ : (π : ℂ) ^ (-s / 2) = ((π : ℂ) ^ (s / 2))⁻¹ := by rw [neg_div, cpow_neg]
  rw [riemannZeta_eq_mul_completedRiemannZeta₀, zetaMulSubOne, hπ]
  rcases eq_or_ne (Complex.Gamma (s / 2 + 1)) 0 with hG | hG
  · simp [hG]
  · field_simp
    ring

theorem riemannZeta_mul_Gammaℝ {s : ℂ} (hs : 0 < s.re) :
    Gammaℝ s * riemannZeta s = completedRiemannZeta s := by
  have hs0 : s ≠ 0 := fun e => by rw [e, zero_re] at hs; exact lt_irrefl _ hs
  rw [riemannZeta_def_of_ne_zero hs0, mul_div_cancel₀ _ (Gammaℝ_ne_zero_of_re_pos hs)]

theorem zetaMulSubOne_div {s : ℂ} (hs : s ≠ 1) : zetaMulSubOne s / (s - 1) ^ 1 = riemannZeta s := by
  rw [zetaMulSubOne_eq hs, pow_one, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hs)]

theorem lSeriesHasSum_zeta {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (fun n => (ζ : ArithmeticFunction ℂ) n) s (zetaMulSubOne s / (s - 1) ^ 1) := by
  rw [zetaMulSubOne_div (ne_one_of_re_ne hs.ne')]
  simpa only [ArithmeticFunction.natCoe_apply] using ArithmeticFunction.LSeriesHasSum_zeta hs

theorem zeta_continuation :
    Selberg.Continuation (ζ : ArithmeticFunction ℂ) zetaGammaFactor 1 zetaMulSubOne := by
  have hπ : (0 : ℝ) < π := pi_pos
  refine ⟨differentiable_zetaMulSubOne, ?_, fun s hs => lSeriesHasSum_zeta hs, ?_⟩
  · refine Selberg.QuadraticGrowth.finiteOrder ?_
    have hG := Selberg.qg_affine Selberg.reciprocal_gamma_growth (1 / 2) 1
    have hc := Selberg.qg_cpow hπ (1 / 2)
    have hp := Selberg.qg_add ((Selberg.qg_add quadraticGrowth_id (Selberg.qg_const (-1))).mul
      (Selberg.qg_add (quadraticGrowth_id.mul quadraticGrowth_completedRiemannZeta₀)
        (Selberg.qg_const (-1)))) quadraticGrowth_id
    have := ((hp.mul hc).mul hG).mul (Selberg.qg_const (1 / 2))
    convert this using 1
    funext s
    simp only [zetaMulSubOne]
    ring_nf
  · intro s h0 h1
    rw [zetaMulSubOne_div (ne_one_of_re_ne h1.ne), zetaMulSubOne_div (one_sub_conj_ne_one h0),
      zetaGammaFactor_factor, zetaGammaFactor_factor, riemannZeta_mul_Gammaℝ h0,
      riemannZeta_mul_Gammaℝ (re_one_sub_conj_pos h1), completedRiemannZeta_one_sub,
      completedRiemannZeta_conj, Complex.conj_conj]
    exact (one_mul _).symm

theorem zeta_one : (ζ : ArithmeticFunction ℂ) 1 = 1 := by
  rw [ArithmeticFunction.natCoe_apply]
  simp

theorem zeta_eq_cmult : (ζ : ArithmeticFunction ℂ) = Selberg.cmult fun _ => 1 := by
  ext n
  rw [ArithmeticFunction.natCoe_apply]
  by_cases hn : n = 0
  · subst hn
    simp [Selberg.cmult]
  · rw [Selberg.cmult_apply hn, ArithmeticFunction.zeta_apply_ne hn]
    simp [Finsupp.prod]

theorem selbergClass_zeta : SelbergClass (ζ : ArithmeticFunction ℂ) := by
  have hc : ∀ p, p.Prime → ‖(fun _ : ℕ => (1 : ℂ)) p‖ ≤ 1 := fun _ _ => by simp
  refine (selbergClass_iff _).mpr ⟨zeta_one, ?_, ?_, _, _, _, zeta_continuation⟩
  · rw [zeta_eq_cmult]
    exact Selberg.cmult_ramanujan hc
  · rw [zeta_eq_cmult]
    exact Selberg.globalEuler_of_local (Selberg.cmult_mult _) (Selberg.cmult_ramanujan hc)
      (Selberg.cmult_euler hc)

theorem degree_one : Selberg.degree (1 : ArithmeticFunction ℂ) = 0 := by
  rw [(Selberg.unit_continuation.hasDegree (by simp)).eq]
  change 2 * ∑ j : Fin 0, Fin.elim0 j = (0 : ℝ)
  simp

end B0072
