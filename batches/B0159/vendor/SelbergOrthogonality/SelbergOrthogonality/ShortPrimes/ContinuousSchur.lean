module

public import SelbergOrthogonality.ShortPrimes.MeanSquare
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

@[expose] public section

noncomputable section

open Complex MeasureTheory Finset ComplexConjugate

namespace Selberg.ShortPrimes

def kern (t t' : ℝ) : ℝ := (1 + (t - t') ^ 2)⁻¹

theorem kern_pos (t t' : ℝ) : 0 < kern t t' := by
  unfold kern
  positivity

theorem kern_symm (t t' : ℝ) : kern t t' = kern t' t := by
  unfold kern
  ring

theorem continuous_kern : Continuous fun p : ℝ × ℝ => kern p.1 p.2 := by
  unfold kern
  exact (continuous_const.add ((continuous_fst.sub continuous_snd).pow 2)).inv₀
    fun p => (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)).ne'

theorem integral_kern_le (T t : ℝ) : ∫ t' in -T..T, kern t t' ≤ Real.pi := by
  have h1 : ∫ t' in -T..T, kern t t' = ∫ u in t - T..t - -T, (1 + u ^ 2)⁻¹ := by
    rw [← intervalIntegral.integral_comp_sub_left (fun u => (1 + u ^ 2)⁻¹) t]
    rfl
  rw [h1, integral_inv_one_add_sq]
  have := Real.arctan_lt_pi_div_two (t - -T)
  have := Real.neg_pi_div_two_lt_arctan (t - T)
  linarith

theorem continuous_parametric_kern {f : ℝ → ℝ → ℝ} (hf : Continuous fun p : ℝ × ℝ => f p.1 p.2)
    (a b : ℝ) : Continuous fun t => ∫ t' in a..b, f t t' :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf a b

theorem integrableOn_uIoc_prod {E : Type*} [NormedAddCommGroup E] {F : ℝ → ℝ → E}
    (hF : Continuous fun p : ℝ × ℝ => F p.1 p.2)
    (a b c d : ℝ) : IntegrableOn (Function.uncurry F) (Set.uIoc a b ×ˢ Set.uIoc c d) := by
  refine IntegrableOn.mono_set ?_ (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
  exact (hF.continuousOn).integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)

theorem double_integral_amgm {T : ℝ} (hT : 0 ≤ T) {a : ℝ → ℝ} (ha : Continuous a) :
    ∫ t in -T..T, ∫ t' in -T..T, a t * a t' * kern t t' ≤
      Real.pi * ∫ t in -T..T, a t ^ 2 := by
  have hk := continuous_kern
  have c1 : Continuous fun p : ℝ × ℝ => a p.1 * a p.2 * kern p.1 p.2 :=
    ((ha.comp continuous_fst).mul (ha.comp continuous_snd)).mul hk
  have c2 : Continuous fun p : ℝ × ℝ => a p.1 ^ 2 * kern p.1 p.2 :=
    ((ha.comp continuous_fst).pow 2).mul hk
  have c3 : Continuous fun p : ℝ × ℝ => a p.2 ^ 2 * kern p.1 p.2 :=
    ((ha.comp continuous_snd).pow 2).mul hk
  have c4 : Continuous fun p : ℝ × ℝ => (a p.1 ^ 2 * kern p.1 p.2 + a p.2 ^ 2 * kern p.1 p.2) / 2 :=
    (c2.add c3).div_const 2
  have hle : ∫ t in -T..T, ∫ t' in -T..T, a t * a t' * kern t t' ≤
      ∫ t in -T..T, ∫ t' in -T..T, (a t ^ 2 * kern t t' + a t' ^ 2 * kern t t') / 2 := by
    refine intervalIntegral.integral_mono_on (by linarith)
      ((continuous_parametric_kern c1 _ _).intervalIntegrable _ _)
      ((continuous_parametric_kern c4 _ _).intervalIntegrable _ _) fun t _ => ?_
    refine intervalIntegral.integral_mono_on (by linarith)
      ((c1.comp (Continuous.prodMk_right t)).intervalIntegrable _ _)
      ((c4.comp (Continuous.prodMk_right t)).intervalIntegrable _ _) fun t' _ => ?_
    have := kern_pos t t'
    nlinarith [sq_nonneg (a t - a t'), mul_nonneg (sq_nonneg (a t - a t')) this.le]
  have hsplit : ∫ t in -T..T, ∫ t' in -T..T, (a t ^ 2 * kern t t' + a t' ^ 2 * kern t t') / 2 =
      (∫ t in -T..T, ∫ t' in -T..T, a t ^ 2 * kern t t') / 2 +
        (∫ t in -T..T, ∫ t' in -T..T, a t' ^ 2 * kern t t') / 2 := by
    have e : ∀ t, ∫ t' in -T..T, (a t ^ 2 * kern t t' + a t' ^ 2 * kern t t') / 2 =
        (∫ t' in -T..T, a t ^ 2 * kern t t') / 2 + (∫ t' in -T..T, a t' ^ 2 * kern t t') / 2 := by
      intro t
      have i2 : IntervalIntegrable (fun t' => a t ^ 2 * kern t t') volume (-T) T :=
        (c2.comp (Continuous.prodMk_right t)).intervalIntegrable _ _
      have i3 : IntervalIntegrable (fun t' => a t' ^ 2 * kern t t') volume (-T) T :=
        (c3.comp (Continuous.prodMk_right t)).intervalIntegrable _ _
      rw [intervalIntegral.integral_div, intervalIntegral.integral_add i2 i3, add_div]
    simp_rw [e]
    rw [intervalIntegral.integral_add
      (((continuous_parametric_kern c2 _ _).div_const 2).intervalIntegrable _ _)
      (((continuous_parametric_kern c3 _ _).div_const 2).intervalIntegrable _ _),
      intervalIntegral.integral_div, intervalIntegral.integral_div]
  have hswap : ∫ t in -T..T, ∫ t' in -T..T, a t' ^ 2 * kern t t' =
      ∫ t in -T..T, ∫ t' in -T..T, a t ^ 2 * kern t t' := by
    rw [intervalIntegral_intervalIntegral_swap (integrableOn_uIoc_prod c3 _ _ _ _)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    refine intervalIntegral.integral_congr fun t' _ => ?_
    rw [kern_symm]
  have hbound : ∫ t in -T..T, ∫ t' in -T..T, a t ^ 2 * kern t t' ≤
      ∫ t in -T..T, a t ^ 2 * Real.pi := by
    refine intervalIntegral.integral_mono_on (by linarith)
      ((continuous_parametric_kern c2 _ _).intervalIntegrable _ _)
      (((ha.pow 2).mul continuous_const).intervalIntegrable _ _) fun t _ => ?_
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_kern_le T t) (sq_nonneg _)
  rw [hsplit, hswap] at hle
  rw [intervalIntegral.integral_mul_const] at hbound
  linarith

def capPow (a x u : ℝ) : ℂ := ((max x a : ℝ) : ℂ) ^ ((u : ℂ) * I)

theorem continuous_capPow {a : ℝ} (ha : 0 < a) :
    Continuous fun p : ℝ × ℝ => capPow a p.1 p.2 := by
  unfold capPow
  refine Continuous.cpow ?_ ?_ ?_
  · exact continuous_ofReal.comp (continuous_fst.max continuous_const)
  · exact (continuous_ofReal.comp continuous_snd).mul continuous_const
  · intro p
    exact ofReal_mem_slitPlane.mpr (lt_max_of_lt_right ha)

theorem capPow_eq {a x : ℝ} (hx : a ≤ x) (u : ℝ) : capPow a x u = (x : ℂ) ^ ((u : ℂ) * I) := by
  unfold capPow
  rw [max_eq_left hx]

theorem capPow_mul_conj {a : ℝ} (ha : 0 < a) (x t t' : ℝ) :
    capPow a x t * conj (capPow a x t') = capPow a x (t - t') := by
  have hm : 0 < max x a := lt_max_of_lt_right ha
  have h0 : ((max x a : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hm.ne'
  unfold capPow
  rw [conj_ofReal_cpow hm, ← cpow_add _ _ h0]
  congr 1
  simp only [map_mul, conj_ofReal, conj_I]
  push_cast
  ring

theorem integral_trap_normSq_le {A B T : ℝ} (hA : 0 < A) (hAB : A ≤ B) (hT : 0 ≤ T)
    {G : ℝ → ℂ} (hG : Continuous G) :
    ∫ x in A / 2..2 * B, trap A B x * ‖∫ t in -T..T, G t * capPow (A / 2) x t‖ ^ 2 ≤
      8 * B * Real.pi * ∫ t in -T..T, ‖G t‖ ^ 2 := by
  have hB : 0 < B := hA.trans_le hAB
  have ha : 0 < A / 2 := by positivity
  have hTT : -T ≤ T := by linarith
  have hab : A / 2 ≤ 2 * B := by linarith
  set a := A / 2 with ha_def
  set H : ℝ → ℂ := fun x => ∫ t in -T..T, G t * capPow a x t with hH_def
  have hHc : Continuous H :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x t => G t * capPow a x t)
      ((hG.comp continuous_snd).mul (continuous_capPow ha)) _ _
  have hconjH : ∀ x, conj (H x) = ∫ t' in -T..T, conj (G t') * conj (capPow a x t') := by
    intro x
    simp only [hH_def]
    rw [intervalIntegral.integral_of_le hTT, intervalIntegral.integral_of_le hTT, ← integral_conj]
    simp only [map_mul]
  have hc1 : Continuous fun p : ℝ × ℝ =>
      (trap A B p.1 : ℂ) * G p.2 * capPow a p.1 p.2 * conj (H p.1) :=
    (((continuous_ofReal.comp ((continuous_trap A B).comp continuous_fst)).mul
      (hG.comp continuous_snd)).mul (continuous_capPow ha)).mul
      ((Complex.continuous_conj.comp hHc).comp continuous_fst)
  have s1 : ((∫ x in a..2 * B, trap A B x * ‖H x‖ ^ 2 : ℝ) : ℂ) =
      ∫ x in a..2 * B, ∫ t in -T..T, (trap A B x : ℂ) * G t * capPow a x t * conj (H x) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun x _ => ?_
    have e : ∀ t, (trap A B x : ℂ) * G t * capPow a x t * conj (H x) =
        ((trap A B x : ℂ) * conj (H x)) * (G t * capPow a x t) := fun t => by ring
    simp_rw [e]
    rw [intervalIntegral.integral_const_mul]
    simp only [hH_def]
    rw [ofReal_mul, ← normSq_eq_norm_sq, ← mul_conj]
    ring
  set J : ℝ → ℂ := fun t => ∫ t' in -T..T, ∫ x in a..2 * B,
      conj (G t') * ((trap A B x : ℂ) * capPow a x (t - t')) with hJ_def
  have s2 : ∫ x in a..2 * B, ∫ t in -T..T, (trap A B x : ℂ) * G t * capPow a x t * conj (H x) =
      ∫ t in -T..T, G t * J t := by
    rw [intervalIntegral_intervalIntegral_swap (integrableOn_uIoc_prod hc1 _ _ _ _)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    have e1 : ∀ x, (trap A B x : ℂ) * G t * capPow a x t * conj (H x) =
        G t * ((trap A B x : ℂ) * capPow a x t * conj (H x)) := fun x => by ring
    simp_rw [e1]
    rw [intervalIntegral.integral_const_mul]
    congr 1
    have e2 : ∀ x, (trap A B x : ℂ) * capPow a x t * conj (H x) =
        ∫ t' in -T..T, conj (G t') * ((trap A B x : ℂ) * capPow a x (t - t')) := by
      intro x
      rw [hconjH x, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t' _ => ?_
      rw [← capPow_mul_conj ha]
      ring
    simp_rw [e2]
    have hc2 : Continuous fun p : ℝ × ℝ =>
        conj (G p.2) * ((trap A B p.1 : ℂ) * capPow a p.1 (t - p.2)) :=
      (Complex.continuous_conj.comp (hG.comp continuous_snd)).mul
        ((continuous_ofReal.comp ((continuous_trap A B).comp continuous_fst)).mul
          ((continuous_capPow ha).comp (continuous_fst.prodMk (continuous_const.sub continuous_snd))))
    rw [intervalIntegral_intervalIntegral_swap (integrableOn_uIoc_prod hc2 _ _ _ _)]
  have hK : ∀ τ : ℝ, ‖∫ x in a..2 * B, (trap A B x : ℂ) * capPow a x τ‖ ≤ 8 * B * kern τ 0 := by
    intro τ
    have e : ∫ x in a..2 * B, (trap A B x : ℂ) * capPow a x τ =
        ∫ x in A / 2..2 * B, (trap A B x : ℂ) * (x : ℂ) ^ ((τ : ℂ) * I) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le hab] at hx
      rw [capPow_eq hx.1]
    rw [e]
    refine (norm_integral_trap_cpow_le hA hAB τ).trans (le_of_eq ?_)
    unfold kern
    rw [sub_zero, div_eq_mul_inv]
  have hJ : ∀ t, ‖J t‖ ≤ ∫ t' in -T..T, ‖G t'‖ * (8 * B * kern t t') := by
    intro t
    refine intervalIntegral.norm_integral_le_of_norm_le hTT
      (Filter.Eventually.of_forall fun t' _ => ?_)
      ((hG.norm.mul (continuous_const.mul (continuous_kern.comp
        (continuous_const.prodMk continuous_id)))).intervalIntegrable _ _)
    rw [intervalIntegral.integral_const_mul, norm_mul, Complex.norm_conj]
    refine mul_le_mul_of_nonneg_left ((hK (t - t')).trans (le_of_eq ?_)) (norm_nonneg _)
    unfold kern
    rw [sub_zero]
  have hgc : Continuous fun t => 8 * B * ∫ t' in -T..T, ‖G t‖ * ‖G t'‖ * kern t t' :=
    continuous_const.mul (continuous_parametric_kern
      (((hG.norm.comp continuous_fst).mul (hG.norm.comp continuous_snd)).mul continuous_kern) _ _)
  have s3 : ‖∫ t in -T..T, G t * J t‖ ≤
      ∫ t in -T..T, 8 * B * ∫ t' in -T..T, ‖G t‖ * ‖G t'‖ * kern t t' := by
    refine intervalIntegral.norm_integral_le_of_norm_le hTT
      (Filter.Eventually.of_forall fun t _ => ?_) (hgc.intervalIntegrable _ _)
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_left (hJ t) (norm_nonneg _)).trans (le_of_eq ?_)
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t' _ => ?_
    ring
  have s4 := double_integral_amgm hT hG.norm
  rw [intervalIntegral.integral_const_mul] at s3
  have s5 : ∫ x in a..2 * B, trap A B x * ‖H x‖ ^ 2 ≤
      ‖((∫ x in a..2 * B, trap A B x * ‖H x‖ ^ 2 : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact le_abs_self _
  rw [s1, s2] at s5
  have h8 : 0 ≤ 8 * B := by positivity
  calc _ ≤ 8 * B * ∫ t in -T..T, ∫ t' in -T..T, ‖G t‖ * ‖G t'‖ * kern t t' := s5.trans s3
    _ ≤ 8 * B * (Real.pi * ∫ t in -T..T, ‖G t‖ ^ 2) := mul_le_mul_of_nonneg_left s4 h8
    _ = _ := by ring

theorem integral_norm_integral_cpow_sq_le {A B T σ : ℝ} (hA : 0 < A) (hAB : A ≤ B) (hT : 0 ≤ T)
    (hσ : 0 ≤ σ) {G : ℝ → ℂ} (hG : Continuous G) :
    ∫ x in A..B, ‖∫ t in -T..T, G t * (x : ℂ) ^ ((σ : ℂ) + t * I)‖ ^ 2 ≤
      8 * B ^ (2 * σ) * B * Real.pi * ∫ t in -T..T, ‖G t‖ ^ 2 := by
  have hB : 0 < B := hA.trans_le hAB
  have ha : 0 < A / 2 := by positivity
  set H : ℝ → ℂ := fun x => ∫ t in -T..T, G t * capPow (A / 2) x t with hH_def
  have hHc : Continuous H :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x t => G t * capPow (A / 2) x t)
      ((hG.comp continuous_snd).mul (continuous_capPow ha)) _ _
  have hBσ : 0 ≤ B ^ (2 * σ) := Real.rpow_nonneg hB.le _
  set f : ℝ → ℝ := fun x => B ^ (2 * σ) * (trap A B x * ‖H x‖ ^ 2) with hf_def
  have hfc : Continuous f :=
    continuous_const.mul ((continuous_trap A B).mul (hHc.norm.pow 2))
  have hpt : ∀ x ∈ Set.Icc A B,
      ‖∫ t in -T..T, G t * (x : ℂ) ^ ((σ : ℂ) + t * I)‖ ^ 2 = x ^ (2 * σ) * ‖H x‖ ^ 2 := by
    intro x hx
    have hx0 : 0 < x := hA.trans_le hx.1
    have hx' : A / 2 ≤ x := by linarith [hx.1]
    have e : ∫ t in -T..T, G t * (x : ℂ) ^ ((σ : ℂ) + t * I) = (x : ℂ) ^ (σ : ℂ) * H x := by
      simp only [hH_def]
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [capPow_eq hx', cpow_add _ _ (ofReal_ne_zero.mpr hx0.ne')]
      ring
    rw [e, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0, ofReal_re, mul_pow,
      ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    congr 2
    push_cast
    ring
  have hcongr : ∫ x in A..B, ‖∫ t in -T..T, G t * (x : ℂ) ^ ((σ : ℂ) + t * I)‖ ^ 2 =
      ∫ x in A..B, x ^ (2 * σ) * ‖H x‖ ^ 2 := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le hAB] at hx
    exact hpt x hx
  rw [hcongr]
  have hint : IntervalIntegrable (fun x => x ^ (2 * σ) * ‖H x‖ ^ 2) volume A B := by
    refine ContinuousOn.intervalIntegrable fun x hx => ?_
    rw [Set.uIcc_of_le hAB] at hx
    exact ((Real.continuousAt_rpow_const x _ (Or.inl (hA.trans_le hx.1).ne')).mul
      (hHc.norm.pow 2).continuousAt).continuousWithinAt
  have t1 : ∫ x in A..B, x ^ (2 * σ) * ‖H x‖ ^ 2 ≤ ∫ x in A..B, f x := by
    refine intervalIntegral.integral_mono_on hAB hint (hfc.intervalIntegrable _ _) fun x hx => ?_
    simp only [hf_def]
    rw [trap_eq_one hA hAB hx.1 hx.2, one_mul]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (hA.trans_le hx.1).le hx.2 (by linarith)) (by positivity)
  have t2 : ∫ x in A..B, f x ≤ ∫ x in A / 2..2 * B, f x :=
    intervalIntegral.integral_mono_interval (by linarith) hAB (by linarith)
      (Filter.Eventually.of_forall fun x => by
        have := trap_nonneg A B x
        simp only [hf_def]
        positivity) (hfc.intervalIntegrable _ _)
  have t3 : ∫ x in A / 2..2 * B, f x =
      B ^ (2 * σ) * ∫ x in A / 2..2 * B, trap A B x * ‖H x‖ ^ 2 :=
    intervalIntegral.integral_const_mul _ _
  have t4 := integral_trap_normSq_le hA hAB hT hG
  calc _ ≤ B ^ (2 * σ) * ∫ x in A / 2..2 * B, trap A B x * ‖H x‖ ^ 2 := t1.trans (t2.trans t3.le)
    _ ≤ B ^ (2 * σ) * (8 * B * Real.pi * ∫ t in -T..T, ‖G t‖ ^ 2) :=
        mul_le_mul_of_nonneg_left t4 hBσ
    _ = _ := by ring

end Selberg.ShortPrimes
