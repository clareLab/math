module

public import Mathlib.Analysis.MellinInversion
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

noncomputable section

namespace B0095

open Complex Set MeasureTheory

def mellinKernel (w : ℂ) : ℂ := 1 / ((w + 1 / 2) * (3 / 2 - w))

def mellinWeight (y : ℝ) : ℝ := min (y ^ (-(1 / 2) : ℝ)) (y ^ (3 / 2 : ℝ))

theorem mellinWeight_pos {y : ℝ} (hy : 0 < y) : 0 < mellinWeight y :=
  lt_min (Real.rpow_pos_of_pos hy _) (Real.rpow_pos_of_pos hy _)

theorem mellinWeight_le_one {y : ℝ} (hy : 0 < y) : mellinWeight y ≤ 1 := by
  rcases le_total 1 y with h | h
  · exact (min_le_left _ _).trans (Real.rpow_le_one_of_one_le_of_nonpos h (by norm_num))
  · exact (min_le_right _ _).trans (Real.rpow_le_one hy.le h (by norm_num))

theorem mellinWeight_of_one_le {y : ℝ} (hy : 1 ≤ y) : mellinWeight y = y ^ (-(1 / 2) : ℝ) :=
  min_eq_left (Real.rpow_le_rpow_of_exponent_le hy (by norm_num))

theorem mellinWeight_of_le_one {y : ℝ} (hy0 : 0 < y) (hy : y ≤ 1) :
    mellinWeight y = y ^ (3 / 2 : ℝ) :=
  min_eq_right (Real.rpow_le_rpow_of_exponent_ge hy0 hy (by norm_num))

theorem continuousAt_mellinWeight {y : ℝ} (hy : 0 < y) : ContinuousAt mellinWeight y :=
  (Real.continuousAt_rpow_const _ _ (Or.inl hy.ne')).min
    (Real.continuousAt_rpow_const _ _ (Or.inl hy.ne'))

theorem norm_mellinKernel_le {w : ℂ} (h1 : 1 / 4 ≤ |w.re + 1 / 2|)
    (h2 : 1 / 4 ≤ |3 / 2 - w.re|) : ‖mellinKernel w‖ ≤ 16 / (1 + w.im ^ 2) := by
  have ha : (1 + w.im ^ 2) / 16 ≤ ‖w + 1 / 2‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre : (w + 1 / 2).re = w.re + 1 / 2 := by simp
    have him : (w + 1 / 2).im = w.im := by simp
    rw [hre, him]
    nlinarith [sq_abs (w.re + 1 / 2), abs_nonneg (w.re + 1 / 2)]
  have hb : (1 + w.im ^ 2) / 16 ≤ ‖3 / 2 - w‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre : (3 / 2 - w).re = 3 / 2 - w.re := by simp
    have him : (3 / 2 - w).im = -w.im := by simp
    rw [hre, him]
    nlinarith [sq_abs (3 / 2 - w.re), abs_nonneg (3 / 2 - w.re)]
  have hpos : 0 < (1 + w.im ^ 2) / 16 := by positivity
  have hprod : (1 + w.im ^ 2) / 16 ≤ ‖w + 1 / 2‖ * ‖3 / 2 - w‖ := by
    rw [← sq_le_sq₀ hpos.le (by positivity), mul_pow]
    calc ((1 + w.im ^ 2) / 16) ^ 2 = (1 + w.im ^ 2) / 16 * ((1 + w.im ^ 2) / 16) := sq _
      _ ≤ _ := mul_le_mul ha hb hpos.le (sq_nonneg _)
  rw [mellinKernel, norm_div, norm_one, norm_mul,
    div_le_div_iff₀ (hpos.trans_le hprod) (by positivity)]
  linarith

theorem norm_mellinKernel_line {σ : ℝ} (h1 : 1 / 4 ≤ |σ + 1 / 2|) (h2 : 1 / 4 ≤ |3 / 2 - σ|)
    (v : ℝ) : ‖mellinKernel (σ + v * I)‖ ≤ 16 / (1 + v ^ 2) := by
  have h := norm_mellinKernel_le (w := σ + v * I) (by simpa using h1) (by simpa using h2)
  simpa using h

theorem norm_mellinKernel_one_sub (t : ℝ) : ‖mellinKernel (1 - t * I)‖ ≤ 16 / (1 + t ^ 2) := by
  have h := norm_mellinKernel_le (w := 1 - t * I) (by norm_num) (by norm_num)
  simpa using h

theorem mellinKernel_denom_ne_zero {w : ℂ} (h1 : w.re + 1 / 2 ≠ 0) (h2 : 3 / 2 - w.re ≠ 0) :
    (w + 1 / 2) * (3 / 2 - w) ≠ 0 := by
  refine mul_ne_zero (fun h => h1 ?_) (fun h => h2 ?_)
  · have := congrArg Complex.re h
    simpa using this
  · have := congrArg Complex.re h
    simp at this
    linarith

theorem continuous_mellinKernel_line {σ : ℝ} (h1 : σ + 1 / 2 ≠ 0) (h2 : 3 / 2 - σ ≠ 0) :
    Continuous fun v : ℝ => mellinKernel (σ + v * I) := by
  unfold mellinKernel
  refine continuous_const.div (by fun_prop) fun v => mellinKernel_denom_ne_zero ?_ ?_
  · simpa using h1
  · simpa using h2

theorem integrable_mellinKernel_line {σ : ℝ} (h1 : 1 / 4 ≤ |σ + 1 / 2|)
    (h2 : 1 / 4 ≤ |3 / 2 - σ|) : Integrable fun v : ℝ => mellinKernel (σ + v * I) := by
  have h1' : σ + 1 / 2 ≠ 0 := fun h => by rw [h, abs_zero] at h1; norm_num at h1
  have h2' : 3 / 2 - σ ≠ 0 := fun h => by rw [h, abs_zero] at h2; norm_num at h2
  refine (integrable_inv_one_add_sq.const_mul 16).mono'
    (continuous_mellinKernel_line h1' h2').aestronglyMeasurable (Filter.Eventually.of_forall
      fun v => ?_)
  rw [← div_eq_mul_inv]
  exact norm_mellinKernel_line h1 h2 v

theorem cpow_mul_ofReal_rpow {u : ℝ} (hu : 0 < u) (s : ℂ) (a : ℝ) :
    (u : ℂ) ^ s * ((u ^ a : ℝ) : ℂ) = (u : ℂ) ^ (s + a) := by
  rw [ofReal_cpow hu.le, ← cpow_add _ _ (ofReal_ne_zero.mpr hu.ne')]

def inverseMellinRight (u : ℝ) : ℂ := ((mellinWeight u⁻¹ / 2 : ℝ) : ℂ)

def inverseMellinLeft (u : ℝ) : ℂ :=
  (((min (u ^ (-(3 / 2) : ℝ)) (u ^ (1 / 2 : ℝ)) - u ^ (1 / 2 : ℝ)) / 2 : ℝ) : ℂ)

theorem inverseMellinRight_of_le_one {u : ℝ} (hu0 : 0 < u) (hu : u ≤ 1) (s : ℂ) :
    (u : ℂ) ^ (s - 1) • inverseMellinRight u = (u : ℂ) ^ (s - 1 / 2) / 2 := by
  have h1 : 1 ≤ u⁻¹ := one_le_inv_iff₀.mpr ⟨hu0, hu⟩
  have hw : mellinWeight u⁻¹ = u ^ (1 / 2 : ℝ) := by
    rw [mellinWeight_of_one_le h1, Real.inv_rpow hu0.le, Real.rpow_neg hu0.le, inv_inv]
  rw [inverseMellinRight, hw, smul_eq_mul, ofReal_div, ← mul_div_assoc,
    cpow_mul_ofReal_rpow hu0]
  push_cast
  ring_nf

theorem inverseMellinRight_of_one_lt {u : ℝ} (hu : 1 < u) (s : ℂ) :
    (u : ℂ) ^ (s - 1) • inverseMellinRight u = (u : ℂ) ^ (s - 5 / 2) / 2 := by
  have hu0 : 0 < u := one_pos.trans hu
  have hw : mellinWeight u⁻¹ = u ^ (-(3 / 2) : ℝ) := by
    rw [mellinWeight_of_le_one (inv_pos.mpr hu0) (inv_le_one_of_one_le₀ hu.le),
      Real.inv_rpow hu0.le, Real.rpow_neg hu0.le]
  rw [inverseMellinRight, hw, smul_eq_mul, ofReal_div, ← mul_div_assoc,
    cpow_mul_ofReal_rpow hu0]
  push_cast
  ring_nf

theorem inverseMellinLeft_of_le_one {u : ℝ} (hu0 : 0 < u) (hu : u ≤ 1) :
    inverseMellinLeft u = 0 := by
  have hm : min (u ^ (-(3 / 2) : ℝ)) (u ^ (1 / 2 : ℝ)) = u ^ (1 / 2 : ℝ) :=
    min_eq_right (Real.rpow_le_rpow_of_exponent_ge hu0 hu (by norm_num))
  rw [inverseMellinLeft, hm]
  simp

theorem inverseMellinLeft_of_one_lt {u : ℝ} (hu : 1 < u) (s : ℂ) :
    (u : ℂ) ^ (s - 1) • inverseMellinLeft u =
      ((u : ℂ) ^ (s - 5 / 2) - (u : ℂ) ^ (s - 1 / 2)) / 2 := by
  have hu0 : 0 < u := one_pos.trans hu
  have hm : min (u ^ (-(3 / 2) : ℝ)) (u ^ (1 / 2 : ℝ)) = u ^ (-(3 / 2) : ℝ) :=
    min_eq_left (Real.rpow_le_rpow_of_exponent_le hu.le (by norm_num))
  rw [inverseMellinLeft, hm, smul_eq_mul, ofReal_div, ofReal_sub, ← mul_div_assoc, mul_sub,
    cpow_mul_ofReal_rpow hu0, cpow_mul_ofReal_rpow hu0]
  push_cast
  ring_nf

theorem integrableOn_Ioc_cpow {r : ℂ} (hr : -1 < r.re) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ r) (Ioc 0 1) :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    (intervalIntegral.intervalIntegrable_cpow' hr)

theorem integral_Ioc_cpow {r : ℂ} (hr : -1 < r.re) :
    ∫ t in Ioc (0 : ℝ) 1, (t : ℂ) ^ r = 1 / (r + 1) := by
  have hr1 : r + 1 ≠ 0 := fun h => by
    have := congrArg Complex.re h
    simp at this
    linarith
  rw [← intervalIntegral.integral_of_le zero_le_one, integral_cpow (Or.inl hr), ofReal_one,
    one_cpow, ofReal_zero, zero_cpow hr1, sub_zero]

theorem integral_Ioi_one_cpow {r : ℂ} (hr : r.re < -1) :
    ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ r = -1 / (r + 1) := by
  rw [integral_Ioi_cpow_of_lt hr one_pos, ofReal_one, one_cpow]

theorem mellinConvergent_inverseMellinRight {s : ℂ} (h1 : -1 / 2 < s.re) (h2 : s.re < 3 / 2) :
    MellinConvergent inverseMellinRight s := by
  unfold MellinConvergent
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · refine IntegrableOn.congr_fun ((integrableOn_Ioc_cpow (r := s - 1 / 2) ?_).div_const 2)
      (fun t ht => (inverseMellinRight_of_le_one ht.1 ht.2 s).symm) measurableSet_Ioc
    simp
    linarith
  · refine IntegrableOn.congr_fun
      ((integrableOn_Ioi_cpow_of_lt (a := s - 5 / 2) ?_ one_pos).div_const 2)
      (fun t ht => (inverseMellinRight_of_one_lt ht s).symm) measurableSet_Ioi
    simp
    linarith

theorem mellinKernel_eq_add {s : ℂ} (h1 : s + 1 / 2 ≠ 0) (h2 : 3 / 2 - s ≠ 0) :
    mellinKernel s = (1 / (s + 1 / 2) + 1 / (3 / 2 - s)) / 2 := by
  have e : 1 / (s + 1 / 2) + 1 / (3 / 2 - s) = 2 / ((s + 1 / 2) * (3 / 2 - s)) := by
    rw [div_add_div _ _ h1 h2]
    congr 1
    ring
  rw [mellinKernel, e, eq_div_iff two_ne_zero, div_mul_eq_mul_div, one_mul]

theorem mellin_inverseMellinRight {s : ℂ} (h1 : -1 / 2 < s.re) (h2 : s.re < 3 / 2) :
    mellin inverseMellinRight s = mellinKernel s := by
  have hA : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) • inverseMellinRight t) (Ioc 0 1) :=
    (mellinConvergent_inverseMellinRight h1 h2).mono_set
      (Ioc_subset_Ioi_self)
  have hB : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) • inverseMellinRight t) (Ioi 1) :=
    (mellinConvergent_inverseMellinRight h1 h2).mono_set (Ioi_subset_Ioi zero_le_one)
  have ha : -1 < (s - 1 / 2).re := by simp; linarith
  have hb : (s - 5 / 2).re < -1 := by simp; linarith
  have hs1 : s + 1 / 2 ≠ 0 := fun h => by
    have := congrArg Complex.re h
    simp at this
    linarith
  have hs2 : 3 / 2 - s ≠ 0 := fun h => by
    have := congrArg Complex.re h
    simp at this
    linarith
  rw [mellin, ← Ioc_union_Ioi_eq_Ioi zero_le_one,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hA hB,
    setIntegral_congr_fun measurableSet_Ioc
      (fun t ht => inverseMellinRight_of_le_one ht.1 ht.2 s),
    setIntegral_congr_fun measurableSet_Ioi (fun t ht => inverseMellinRight_of_one_lt ht s),
    integral_div, integral_div, integral_Ioc_cpow ha, integral_Ioi_one_cpow hb,
    mellinKernel_eq_add hs1 hs2]
  have e1 : s - 1 / 2 + 1 = s + 1 / 2 := by ring
  have e2 : s - 5 / 2 + 1 = -(3 / 2 - s) := by ring
  rw [e1, e2, neg_div_neg_eq]
  ring

theorem mellinConvergent_inverseMellinLeft {s : ℂ} (h : s.re < -1 / 2) :
    MellinConvergent inverseMellinLeft s := by
  unfold MellinConvergent
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · refine (integrableOn_zero (μ := volume) (s := Ioc (0 : ℝ) 1)).congr_fun
      (fun t ht => ?_) measurableSet_Ioc
    simp [inverseMellinLeft_of_le_one ht.1 ht.2]
  · refine IntegrableOn.congr_fun
      (((integrableOn_Ioi_cpow_of_lt (a := s - 5 / 2) ?_ one_pos).sub
        (integrableOn_Ioi_cpow_of_lt (a := s - 1 / 2) ?_ one_pos)).div_const 2)
      (fun t ht => (inverseMellinLeft_of_one_lt ht s).symm) measurableSet_Ioi
    · simp
      linarith
    · simp
      linarith

theorem mellin_inverseMellinLeft {s : ℂ} (h : s.re < -1 / 2) :
    mellin inverseMellinLeft s = mellinKernel s := by
  have hA : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) • inverseMellinLeft t) (Ioc 0 1) :=
    (mellinConvergent_inverseMellinLeft h).mono_set Ioc_subset_Ioi_self
  have hB : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) • inverseMellinLeft t) (Ioi 1) :=
    (mellinConvergent_inverseMellinLeft h).mono_set (Ioi_subset_Ioi zero_le_one)
  have ha : (s - 5 / 2).re < -1 := by simp; linarith
  have hb : (s - 1 / 2).re < -1 := by simp; linarith
  have hs1 : s + 1 / 2 ≠ 0 := fun h' => by
    have := congrArg Complex.re h'
    simp at this
    linarith
  have hs2 : 3 / 2 - s ≠ 0 := fun h' => by
    have := congrArg Complex.re h'
    simp at this
    linarith
  rw [mellin, ← Ioc_union_Ioi_eq_Ioi zero_le_one,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hA hB,
    setIntegral_congr_fun measurableSet_Ioc (g := fun _ => (0 : ℂ))
      (fun t ht => by simp [inverseMellinLeft_of_le_one ht.1 ht.2]),
    setIntegral_congr_fun measurableSet_Ioi (fun t ht => inverseMellinLeft_of_one_lt ht s),
    integral_zero, zero_add, integral_div,
    integral_sub (integrableOn_Ioi_cpow_of_lt ha one_pos)
      (integrableOn_Ioi_cpow_of_lt hb one_pos),
    integral_Ioi_one_cpow ha, integral_Ioi_one_cpow hb, mellinKernel_eq_add hs1 hs2]
  have e1 : s - 1 / 2 + 1 = s + 1 / 2 := by ring
  have e2 : s - 5 / 2 + 1 = -(3 / 2 - s) := by ring
  rw [e1, e2, neg_div_neg_eq]
  ring

theorem ofReal_inv_cpow_neg {u : ℝ} (hu : 0 < u) (s : ℂ) :
    ((u⁻¹ : ℝ) : ℂ) ^ (-s) = (u : ℂ) ^ s := by
  rw [ofReal_inv, cpow_neg, inv_cpow _ _ (by rw [arg_ofReal_of_nonneg hu.le]; exact
    Real.pi_ne_zero.symm), inv_inv]

theorem integral_mellinKernel_right {u : ℝ} (hu : 0 < u) :
    ∫ v : ℝ, (u : ℂ) ^ (-(((5 / 4 : ℝ) : ℂ) + v * I)) * mellinKernel ((5 / 4 : ℝ) + v * I) =
      ((Real.pi * mellinWeight u⁻¹ : ℝ) : ℂ) := by
  have hline : ∀ v : ℝ, mellin inverseMellinRight ((5 / 4 : ℝ) + v * I) =
      mellinKernel ((5 / 4 : ℝ) + v * I) := fun v =>
    mellin_inverseMellinRight (by simp; norm_num) (by simp; norm_num)
  have hconv : MellinConvergent inverseMellinRight ((5 / 4 : ℝ) : ℂ) :=
    mellinConvergent_inverseMellinRight (by simp; norm_num) (by simp; norm_num)
  have hvert : VerticalIntegrable (mellin inverseMellinRight) (5 / 4 : ℝ) := by
    unfold VerticalIntegrable
    simp_rw [hline]
    exact integrable_mellinKernel_line (by norm_num [abs_of_pos]) (by norm_num [abs_of_pos])
  have hcont : ContinuousAt inverseMellinRight u :=
    continuous_ofReal.continuousAt.comp (((continuousAt_mellinWeight (inv_pos.mpr hu)).comp
      (continuousAt_inv₀ hu.ne')).div_const 2)
  have h := mellinInv_mellin_eq (5 / 4 : ℝ) inverseMellinRight hu hconv hvert hcont
  rw [mellinInv] at h
  simp_rw [hline, smul_eq_mul] at h
  rw [inverseMellinRight, Complex.real_smul] at h
  have hπ : 2 * Real.pi * (1 / (2 * Real.pi)) = 1 := by
    field_simp
  calc _ = ((2 * Real.pi : ℝ) : ℂ) * (((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ v : ℝ, (u : ℂ) ^ (-(((5 / 4 : ℝ) : ℂ) + v * I)) *
          mellinKernel ((5 / 4 : ℝ) + v * I)) := by
        rw [← mul_assoc, ← ofReal_mul, hπ, ofReal_one, one_mul]
    _ = _ := by
        rw [h]
        push_cast
        ring

theorem integral_mellinKernel_left {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) :
    ∫ v : ℝ, (u : ℂ) ^ (-((-(3 / 4) : ℝ) + v * I)) * mellinKernel ((-(3 / 4) : ℝ) + v * I) =
      0 := by
  have hline : ∀ v : ℝ, mellin inverseMellinLeft ((-(3 / 4) : ℝ) + v * I) =
      mellinKernel ((-(3 / 4) : ℝ) + v * I) := fun v =>
    mellin_inverseMellinLeft (by simp; norm_num)
  have hconv : MellinConvergent inverseMellinLeft ((-(3 / 4) : ℝ) : ℂ) :=
    mellinConvergent_inverseMellinLeft (by simp; norm_num)
  have hvert : VerticalIntegrable (mellin inverseMellinLeft) (-(3 / 4) : ℝ) := by
    unfold VerticalIntegrable
    simp_rw [hline]
    exact integrable_mellinKernel_line (by norm_num [abs_of_pos]) (by norm_num [abs_of_pos])
  have hcont : ContinuousAt inverseMellinLeft u := by
    refine continuous_ofReal.continuousAt.comp ?_
    exact ((((Real.continuousAt_rpow_const _ _ (Or.inl hu.ne')).min
      (Real.continuousAt_rpow_const _ _ (Or.inl hu.ne'))).sub
      (Real.continuousAt_rpow_const _ _ (Or.inl hu.ne'))).div_const 2)
  have h := mellinInv_mellin_eq (-(3 / 4) : ℝ) inverseMellinLeft hu hconv hvert hcont
  rw [mellinInv, inverseMellinLeft_of_le_one hu hu1] at h
  simp_rw [hline, smul_eq_mul] at h
  rw [Complex.real_smul] at h
  have hπ : ((1 / (2 * Real.pi) : ℝ) : ℂ) ≠ 0 := by
    rw [ofReal_ne_zero]
    positivity
  exact (mul_eq_zero.mp h).resolve_left hπ

end B0095
