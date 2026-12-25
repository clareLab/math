module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.MellinInversion
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

@[expose] public section

noncomputable section
open Real Filter Set MeasureTheory intervalIntegral
open scoped Topology
namespace Selberg

def bump : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩

def V0 (x : ℝ) : ℝ := bump x

theorem V0_contDiff (n : ℕ) : ContDiff ℝ n V0 := bump.contDiff

theorem V0_one {x : ℝ} (hx : |x| ≤ 1) : V0 x = 1 :=
  bump.one_of_mem_closedBall (show x ∈ Metric.closedBall (0 : ℝ) 1 by simpa [Real.dist_eq] using hx)

theorem V0_zero {x : ℝ} (hx : 2 ≤ |x|) : V0 x = 0 :=
  bump.zero_of_le_dist (show (2 : ℝ) ≤ dist x 0 by simpa [Real.dist_eq] using hx)

theorem V0_nonneg (x : ℝ) : 0 ≤ V0 x := bump.nonneg

theorem V0_le_one (x : ℝ) : V0 x ≤ 1 := bump.le_one

def Db (j : ℕ) : ℝ → ℝ := iteratedDeriv j V0

theorem D_continuous (j : ℕ) : Continuous (Db j) :=
  (V0_contDiff j).continuous_iteratedDeriv j le_rfl

theorem D_hasDerivAt (j : ℕ) (x : ℝ) : HasDerivAt (Db j) (Db (j + 1) x) x := by
  have hd : Differentiable ℝ (iteratedDeriv j V0) :=
    (V0_contDiff (j + 1)).differentiable_iteratedDeriv j (by exact_mod_cast Nat.lt_succ_self j)
  have := (hd x).hasDerivAt
  unfold Db
  rwa [iteratedDeriv_succ]

theorem D_eq_zero_of_eventually {j : ℕ} (hj : 1 ≤ j) {x c : ℝ}
    (h : V0 =ᶠ[𝓝 x] fun _ => c) : Db j x = 0 := by
  have := (h.iteratedDeriv j).eq_of_nhds
  unfold Db
  rw [this, iteratedDeriv_const, ite_eq_right (by omega)]

theorem D_one {j : ℕ} (hj : 1 ≤ j) : Db j 1 = 0 := by
  have hcl : IsClosed {x : ℝ | Db j x = 0} := isClosed_eq (D_continuous j) continuous_const
  have hsub : Ioo (-1 : ℝ) 1 ⊆ {x : ℝ | Db j x = 0} := by
    intro x hx
    apply D_eq_zero_of_eventually hj (c := 1)
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact V0_one (abs_le.mpr ⟨hy.1.le, hy.2.le⟩)
  have := hcl.closure_subset_iff.mpr hsub
  rw [closure_Ioo (by norm_num)] at this
  exact this ⟨by norm_num, le_rfl⟩

theorem D_two {j : ℕ} (hj : 1 ≤ j) : Db j 2 = 0 := by
  have hcl : IsClosed {x : ℝ | Db j x = 0} := isClosed_eq (D_continuous j) continuous_const
  have hsub : Ioi (2 : ℝ) ⊆ {x : ℝ | Db j x = 0} := by
    intro x hx
    apply D_eq_zero_of_eventually hj (c := 0)
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact V0_zero (by rw [abs_of_pos (by linarith [show (2:ℝ) < y from hy])]; exact le_of_lt hy)
  have := hcl.closure_subset_iff.mpr hsub
  rw [closure_Ioi] at this
  exact this (le_refl (2:ℝ))

theorem D_bound (j : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc (1:ℝ) 2, |Db j t| ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (D_continuous j).continuousOn
  exact ⟨max M 0, le_max_right _ _, fun t ht => (hM t ht).trans (le_max_left _ _)⟩

def Ib (j : ℕ) (w : ℂ) : ℂ := ∫ t in (1:ℝ)..2, (Db j t : ℂ) * (t : ℂ) ^ w

def Wb (z : ℂ) : ℂ := -Ib 1 z

theorem cpow_continuousOn (w : ℂ) : ContinuousOn (fun t : ℝ => (t : ℂ) ^ w) (Icc 1 2) := by
  intro t ht
  apply ContinuousAt.continuousWithinAt
  apply ContinuousAt.cpow (Complex.continuous_ofReal.continuousAt) continuousAt_const
  exact Complex.ofReal_mem_slitPlane.mpr (by linarith [ht.1])

theorem integrand_continuousOn (j : ℕ) (w : ℂ) :
    ContinuousOn (fun t : ℝ => (Db j t : ℂ) * (t : ℂ) ^ w) (Icc 1 2) :=
  ((Complex.continuous_ofReal.comp (D_continuous j)).continuousOn).mul (cpow_continuousOn w)

theorem I_ibp {j : ℕ} (hj : 1 ≤ j) {w : ℂ} (hw : w + 1 ≠ 0) :
    Ib j w = -(Ib (j + 1) (w + 1)) / (w + 1) := by
  have hw' : w ≠ -1 := fun h => hw (by rw [h]; ring)
  have hmain := integral_mul_deriv_eq_deriv_mul (a := (1:ℝ)) (b := 2)
    (u := fun t => (Db j t : ℂ)) (u' := fun t => (Db (j + 1) t : ℂ))
    (v := fun t => (t : ℂ) ^ (w + 1) / (w + 1)) (v' := fun t => (t : ℂ) ^ w)
    (fun x _ => (D_hasDerivAt j x).ofReal_comp)
    (fun x hx => by
      have hx1 : (1:ℝ) ≤ x := by rw [uIcc_of_le (by norm_num)] at hx; exact hx.1
      exact hasDerivAt_ofReal_cpow_const' (by linarith) hw')
    ((Complex.continuous_ofReal.comp (D_continuous (j + 1))).intervalIntegrable _ _)
    ((cpow_continuousOn w).intervalIntegrable_of_Icc (by norm_num))
  simp only [D_one hj, D_two hj, Complex.ofReal_zero, zero_mul, sub_zero, zero_sub] at hmain
  unfold Ib
  rw [hmain]
  have : (fun x : ℝ => (Db (j + 1) x : ℂ) * ((x : ℂ) ^ (w + 1) / (w + 1))) =
      fun x => ((Db (j + 1) x : ℂ) * (x : ℂ) ^ (w + 1)) / (w + 1) := by
    funext x; ring
  rw [this, intervalIntegral.integral_div]
  ring

theorem cpow_norm_le {t : ℝ} (ht : t ∈ Icc (1:ℝ) 2) (w : ℂ) :
    ‖(t : ℂ) ^ w‖ ≤ 2 ^ |w.re| := by
  have ht0 : 0 < t := by linarith [ht.1]
  rw [Complex.norm_cpow_eq_rpow_re_of_pos ht0]
  calc t ^ w.re ≤ t ^ |w.re| := Real.rpow_le_rpow_of_exponent_le ht.1 (le_abs_self _)
    _ ≤ 2 ^ |w.re| := Real.rpow_le_rpow ht0.le ht.2 (abs_nonneg _)

theorem I_bound (j : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ w : ℂ, ‖Ib j w‖ ≤ M * 2 ^ |w.re| := by
  obtain ⟨M, hM0, hM⟩ := D_bound j
  refine ⟨M, hM0, fun w => ?_⟩
  unfold Ib
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (1:ℝ)) (b := 2)
    (C := M * 2 ^ |w.re|) (f := fun t : ℝ => (Db j t : ℂ) * (t : ℂ) ^ w) (fun t ht => by
      rw [uIoc_of_le (by norm_num)] at ht
      have ht' : t ∈ Icc (1:ℝ) 2 := ⟨ht.1.le, ht.2⟩
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (hM t ht') (cpow_norm_le ht' w) (norm_nonneg _) hM0)
  calc _ ≤ M * 2 ^ |w.re| * |(2:ℝ) - 1| := this
    _ = M * 2 ^ |w.re| := by norm_num

theorem I_iterate (k : ℕ) (w : ℂ) (hw : ∀ i < k, w + (i + 1 : ℕ) ≠ 0) :
    Ib 1 w * ∏ i ∈ Finset.range k, (w + (i + 1 : ℕ)) = (-1) ^ k * Ib (k + 1) (w + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih (fun i hi => hw i (by omega))]
    have hk := hw k (by omega)
    have hk' : (w + k) + 1 ≠ 0 := by
      have : (w + (k + 1 : ℕ)) = (w + k) + 1 := by push_cast; ring
      rwa [← this]
    rw [I_ibp (by omega) hk', pow_succ]
    have : (w + (k + 1 : ℕ)) = (w + k) + 1 := by push_cast; ring
    rw [this]
    field_simp

theorem W_decay (k : ℕ) (B : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : ℂ, |z.re| ≤ B → ‖Wb z‖ * (1 + |z.im|) ^ k ≤ K := by
  obtain ⟨M1, hM1, hb1⟩ := I_bound 1
  obtain ⟨M, hM, hb⟩ := I_bound (k + 1)
  refine ⟨max (M1 * 2 ^ B * 2 ^ k) (M * 2 ^ (B + k) * 2 ^ k), le_max_of_le_left (by positivity),
    fun z hz => ?_⟩
  have hW1 : ‖Wb z‖ ≤ M1 * 2 ^ B := by
    unfold Wb
    rw [norm_neg]
    exact (hb1 z).trans (by gcongr; norm_num)
  rcases le_or_gt |z.im| 1 with hy | hy
  · apply le_max_of_le_left
    have : (1 + |z.im|) ^ k ≤ 2 ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
    calc ‖Wb z‖ * (1 + |z.im|) ^ k ≤ (M1 * 2 ^ B) * 2 ^ k :=
          mul_le_mul hW1 this (by positivity) (by positivity)
      _ = _ := by ring
  · apply le_max_of_le_right
    have hne : ∀ i < k, z + (i + 1 : ℕ) ≠ 0 := by
      intro i _ h
      have := congrArg Complex.im h
      simp at this
      rw [this] at hy
      simp at hy
      linarith
    have hit := I_iterate k z hne
    have hfac : ∀ i ∈ Finset.range k, (1 + |z.im|) / 2 ≤ ‖z + (i + 1 : ℕ)‖ := by
      intro i _
      have := Complex.abs_im_le_norm (z + (i + 1 : ℕ))
      simp only [Complex.add_im, Complex.natCast_im, add_zero] at this
      linarith
    have hprod : ((1 + |z.im|) / 2) ^ k ≤ ∏ i ∈ Finset.range k, ‖z + (i + 1 : ℕ)‖ := by
      have hc : ∏ _i ∈ Finset.range k, (1 + |z.im|) / 2 = ((1 + |z.im|) / 2) ^ k := by
        rw [Finset.prod_const, Finset.card_range]
      rw [← hc]
      exact Finset.prod_le_prod₀ (fun _ _ => by positivity) hfac
    have hnorm : ‖Wb z‖ * ∏ i ∈ Finset.range k, ‖z + (i + 1 : ℕ)‖ ≤ M * 2 ^ (B + k) := by
      unfold Wb
      rw [norm_neg, ← norm_prod, ← norm_mul, hit, norm_mul, norm_pow, norm_neg, norm_one,
        one_pow, one_mul]
      refine (hb (z + k)).trans ?_
      gcongr
      · norm_num
      · simp only [Complex.add_re, Complex.natCast_re]
        calc |z.re + k| ≤ |z.re| + |(k:ℝ)| := abs_add_le _ _
          _ ≤ B + k := by rw [Nat.abs_cast]; linarith
    have h2 : ‖Wb z‖ * ((1 + |z.im|) / 2) ^ k ≤ M * 2 ^ (B + k) :=
      (mul_le_mul_of_nonneg_left hprod (norm_nonneg _)).trans hnorm
    rw [div_pow] at h2
    have h2k : (0:ℝ) < 2 ^ k := by positivity
    calc ‖Wb z‖ * (1 + |z.im|) ^ k = (‖Wb z‖ * ((1 + |z.im|) ^ k / 2 ^ k)) * 2 ^ k := by
          field_simp
      _ ≤ M * 2 ^ (B + k) * 2 ^ k := by gcongr

theorem W_zero : Wb 0 = 1 := by
  unfold Wb Ib
  simp only [Complex.cpow_zero, mul_one]
  rw [intervalIntegral.integral_ofReal]
  have : ∫ t in (1:ℝ)..2, Db 1 t = Db 0 2 - Db 0 1 :=
    integral_eq_sub_of_hasDerivAt (fun x _ => D_hasDerivAt 0 x)
      ((D_continuous 1).intervalIntegrable _ _)
  rw [this]
  simp only [Db, iteratedDeriv_zero]
  rw [V0_zero (by norm_num), V0_one (by norm_num)]
  norm_num

end Selberg
