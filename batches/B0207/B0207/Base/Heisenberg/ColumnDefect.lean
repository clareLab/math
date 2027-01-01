module

public import B0207.Base.Heisenberg.ColumnSupremum
public import B0207.Base.Heisenberg.HomogeneousDistance

@[expose] public section

namespace B0207

open MeasureTheory Set ComplexConjugate Filter Topology
open scoped ContDiff ComplexOrder

variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  {g : ℝ × ℝ × ℝ → StrongDual ℂ B}

noncomputable def columnDefect (g : ℝ × ℝ × ℝ → StrongDual ℂ B) (κ : ℝ) (u : Fin 2 → B)
    (φ : ℝ × ℝ × ℝ → ℝ) : ℝ :=
  κ * (∫ x, φ x) - (∑ i, horizontalGradient g φ i (star (u i))).re

noncomputable def differenceDefect (g : ℝ × ℝ × ℝ → StrongDual ℂ B) (κ : ℝ) (u : Fin 2 → B)
    (t : ℝ) (x : ℝ × ℝ × ℝ) : ℝ :=
  κ - ∑ i, ((t⁻¹ • (g (realHeisenbergMul x (horizontalPoint (t • standardBasis i))) - g x))
    (star (u i))).re

noncomputable def realEvaluation (b : B) : StrongDual ℂ B →L[ℝ] ℝ :=
  Complex.reCLM.comp ((ContinuousLinearMap.apply ℂ ℂ b).restrictScalars ℝ)

omit [PartialOrder B] [StarOrderedRing B] in
theorem realEvaluation_apply (b : B) (Λ : StrongDual ℂ B) : realEvaluation b Λ = (Λ b).re :=
  rfl

omit [PartialOrder B] [StarOrderedRing B] in
theorem integral_mul_differenceDefect (hg : Continuous g) (κ : ℝ) (u : Fin 2 → B) (t : ℝ)
    {φ : ℝ × ℝ × ℝ → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    ∫ x, φ x * differenceDefect g κ u t x = κ * (∫ x, φ x) - ∑ i, realEvaluation (star (u i))
      (t⁻¹ • ∫ x, φ x • (g (realHeisenbergMul x (horizontalPoint (t • standardBasis i))) -
        g x)) := by
  have hD : ∀ i, Integrable fun x => φ x • (g (realHeisenbergMul x
      (horizontalPoint (t • standardBasis i))) - g x) := fun i =>
    integrable_smul_of_hasCompactSupport
      ((hg.comp (continuous_realHeisenbergMul_right _)).sub hg) hφ hφc
  have e : ∀ x, φ x * differenceDefect g κ u t x = κ * φ x - ∑ i, realEvaluation (star (u i))
      (t⁻¹ • (φ x • (g (realHeisenbergMul x (horizontalPoint (t • standardBasis i))) -
        g x))) := fun x => by
    unfold differenceDefect
    rw [mul_sub, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [realEvaluation_apply, FunLike.coe_smul, Pi.smul_apply,
        Complex.real_smul, Complex.re_ofReal_mul]
      ring
  have hD' : ∀ i, Integrable fun x => t⁻¹ • (φ x • (g (realHeisenbergMul x
      (horizontalPoint (t • standardBasis i))) - g x)) := fun i => (hD i).smul t⁻¹
  have hT : ∀ i, Integrable fun x => realEvaluation (star (u i)) (t⁻¹ • (φ x •
      (g (realHeisenbergMul x (horizontalPoint (t • standardBasis i))) - g x))) := fun i =>
    (realEvaluation (star (u i))).integrable_comp (hD' i)
  simp only [e]
  rw [integral_sub ((hφ.integrable_of_hasCompactSupport hφc).const_mul κ)
    (integrable_finsetSum _ fun i _ => hT i), integral_const_mul,
    integral_finsetSum _ fun i _ => hT i]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(realEvaluation (star (u i))).integral_comp_comm (hD' i), integral_smul]

omit [PartialOrder B] [StarOrderedRing B] in
theorem columnDefect_eq (κ : ℝ) (u : Fin 2 → B) (φ : ℝ × ℝ × ℝ → ℝ) :
    columnDefect g κ u φ = κ * (∫ x, φ x) -
      ∑ i, realEvaluation (star (u i)) (horizontalGradient g φ i) := by
  simp only [columnDefect, realEvaluation_apply, Complex.re_sum]

omit [PartialOrder B] [StarOrderedRing B] in
theorem tendsto_integral_mul_differenceDefect (hg : Continuous g) (κ : ℝ) (u : Fin 2 → B)
    {φ : ℝ × ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    Tendsto (fun t => ∫ x, φ x * differenceDefect g κ u t x) (𝓝[≠] 0)
      (𝓝 (columnDefect g κ u φ)) := by
  simp only [integral_mul_differenceDefect hg κ u _ hφ.continuous hφc, columnDefect_eq]
  refine tendsto_const_nhds.sub (tendsto_finsetSum _ fun i _ => ?_)
  exact ((realEvaluation (star (u i))).continuous.tendsto _).comp
    (tendsto_slope_distributionalDerivative hg hφ hφc (standardBasis i))

omit [PartialOrder B] [StarOrderedRing B] in
theorem continuous_differenceDefect (hg : Continuous g) (κ : ℝ) (u : Fin 2 → B) (t : ℝ) :
    Continuous (differenceDefect g κ u t) := by
  unfold differenceDefect
  refine continuous_const.sub (continuous_finsetSum _ fun i _ => ?_)
  exact Complex.continuous_re.comp ((ContinuousLinearMap.apply ℂ ℂ (star (u i))).continuous.comp
    (((hg.comp (continuous_realHeisenbergMul_right _)).sub hg).const_smul t⁻¹))

omit [PartialOrder B] [StarOrderedRing B] in
theorem abs_differenceDefect_le {L κ : ℝ}
    (hL : ∀ i x t, ‖g (realHeisenbergMul x (horizontalPoint (t • standardBasis i))) - g x‖ ≤
      L * |t|) {u : Fin 2 → B} (hu : ∀ i, ‖u i‖ ≤ 1) {t : ℝ} (ht : t ≠ 0)
    (x : ℝ × ℝ × ℝ) : |differenceDefect g κ u t x| ≤ |κ| + 2 * L := by
  have hL0 : 0 ≤ L := by
    have := (norm_nonneg _).trans (hL 0 x 1)
    simpa using this
  have hterm : ∀ i, |((t⁻¹ • (g (realHeisenbergMul x (horizontalPoint (t • standardBasis i))) -
      g x)) (star (u i))).re| ≤ L := fun i => by
    have hΛ : ‖t⁻¹ • (g (realHeisenbergMul x (horizontalPoint (t • standardBasis i))) - g x)‖ ≤
        L := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv]
      calc |t|⁻¹ * ‖g (realHeisenbergMul x (horizontalPoint (t • standardBasis i))) - g x‖ ≤
            |t|⁻¹ * (L * |t|) := mul_le_mul_of_nonneg_left (hL i x t) (by positivity)
        _ = L := by field_simp
    have hu' : ‖star (u i)‖ ≤ 1 := by rw [norm_star]; exact hu i
    calc |((t⁻¹ • (g (realHeisenbergMul x (horizontalPoint (t • standardBasis i))) -
          g x)) (star (u i))).re| ≤ ‖(t⁻¹ • (g (realHeisenbergMul x
            (horizontalPoint (t • standardBasis i))) - g x)) (star (u i))‖ :=
          Complex.abs_re_le_norm _
      _ ≤ ‖t⁻¹ • (g (realHeisenbergMul x (horizontalPoint (t • standardBasis i))) - g x)‖ *
          ‖star (u i)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ L * 1 := mul_le_mul hΛ hu' (norm_nonneg _) hL0
      _ = L := mul_one L
  unfold differenceDefect
  rw [Fin.sum_univ_two]
  have h0 := hterm 0
  have h1 := hterm 1
  have hk := abs_le.1 (le_refl |κ|)
  rw [abs_le] at h0 h1 ⊢
  constructor <;> linarith [h0.1, h0.2, h1.1, h1.2, neg_abs_le κ, le_abs_self κ]

omit [PartialOrder B] [StarOrderedRing B] in
theorem columnDefect_smul_add (hg : Continuous g) (κ : ℝ) (u : Fin 2 → B) {φ ψ : ℝ × ℝ × ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (hψ : ContDiff ℝ 1 ψ)
    (hψc : HasCompactSupport ψ) (c : ℝ) :
    columnDefect g κ u (c • φ + ψ) = c * columnDefect g κ u φ + columnDefect g κ u ψ := by
  have hi : ∫ x, (c • φ + ψ) x = c * (∫ x, φ x) + ∫ x, ψ x := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [integral_add ((hφ.continuous.integrable_of_hasCompactSupport hφc).const_mul c)
      (hψ.continuous.integrable_of_hasCompactSupport hψc), integral_const_mul]
  rw [columnDefect_eq, columnDefect_eq, columnDefect_eq, hi,
    horizontalGradient_smul_add hg hφ hφc hψ hψc c]
  simp only [Pi.add_apply, Pi.smul_apply, map_add, map_smul, smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem columnDefect_nonneg {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ : IsColumnBound g κ) {u : Fin 2 → B}
    (hu : ∑ i, star (u i) * u i ≤ 1) {φ : ℝ × ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (hφ0 : ∀ x, 0 ≤ φ x) : 0 ≤ columnDefect g κ u φ := by
  have h := hκ φ hφ hφc hφ0 (fun i => star (u i))
  simp only [star_star] at h
  have hn : ‖∑ i, star (u i) * u i‖ ≤ 1 :=
    (CStarAlgebra.norm_le_one_iff_of_nonneg _
      (Finset.sum_nonneg fun i _ => star_mul_self_nonneg _)).2 hu
  have hs : Real.sqrt ‖∑ i, star (u i) * u i‖ ≤ 1 := Real.sqrt_le_one.mpr hn
  have hI : 0 ≤ κ * ∫ x, φ x := mul_nonneg hκ0 (integral_nonneg hφ0)
  unfold columnDefect
  have := (Complex.re_le_norm _).trans (h.trans (mul_le_of_le_one_right hI hs))
  linarith

theorem columnDefect_le_of_le (hg : Continuous g) {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ : IsColumnBound g κ)
    {u : Fin 2 → B} (hu : ∑ i, star (u i) * u i ≤ 1) {φ ψ : ℝ × ℝ × ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hle : ∀ x, φ x ≤ ψ x) :
    columnDefect g κ u φ ≤ columnDefect g κ u ψ := by
  have h1 : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast le_top)
  have hd : ContDiff ℝ ∞ (ψ - φ) := hψ.sub hφ
  have hdc : HasCompactSupport (ψ - φ) := hψc.sub hφc
  have e : (1 : ℝ) • (ψ - φ) + φ = ψ := by
    funext x
    simp
  have k := columnDefect_smul_add hg κ u (hd.of_le (by exact_mod_cast le_top)) hdc h1 hφc 1
  rw [e, one_mul] at k
  have k0 := columnDefect_nonneg hκ0 hκ hu hd hdc fun x => sub_nonneg.2 (hle x)
  linarith

omit [PartialOrder B] [StarOrderedRing B] in
theorem columnDefect_smul (κ : ℝ) (u : Fin 2 → B) {φ : ℝ × ℝ × ℝ → ℝ}
    (hφ : Differentiable ℝ φ) (c : ℝ) :
    columnDefect g κ u (c • φ) = c * columnDefect g κ u φ := by
  rw [columnDefect_eq, columnDefect_eq, horizontalGradient_smul c hφ]
  simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul, map_smul, ← Finset.mul_sum]
  ring

noncomputable def unitBump : ContDiffBump (0 : ℝ) :=
  ⟨1, 2, one_pos, one_lt_two⟩

noncomputable def heisenbergBoxBump (s : ℝ) (y : ℝ × ℝ × ℝ) : ℝ :=
  unitBump (y.1 / s) * unitBump (y.2.1 / s) * unitBump (y.2.2 / s ^ 2)

theorem contDiff_heisenbergBoxBump (s : ℝ) : ContDiff ℝ ∞ (heisenbergBoxBump s) := by
  have h : ContDiff ℝ ∞ (fun t : ℝ => unitBump t) := unitBump.contDiff
  unfold heisenbergBoxBump
  exact ((h.comp (contDiff_fst.div_const s)).mul (h.comp ((contDiff_fst.comp contDiff_snd).div_const
    s))).mul (h.comp ((contDiff_snd.comp contDiff_snd).div_const (s ^ 2)))

theorem heisenbergBoxBump_nonneg (s : ℝ) (y : ℝ × ℝ × ℝ) : 0 ≤ heisenbergBoxBump s y :=
  mul_nonneg (mul_nonneg unitBump.nonneg unitBump.nonneg) unitBump.nonneg

theorem heisenbergBoxBump_le_one (s : ℝ) (y : ℝ × ℝ × ℝ) : heisenbergBoxBump s y ≤ 1 :=
  calc heisenbergBoxBump s y ≤ 1 * 1 * 1 :=
        mul_le_mul (mul_le_mul unitBump.le_one unitBump.le_one unitBump.nonneg zero_le_one)
          unitBump.le_one unitBump.nonneg (by norm_num)
    _ = 1 := by norm_num

theorem unitBump_eq_one {t : ℝ} (ht : |t| ≤ 1) : unitBump t = 1 :=
  unitBump.one_of_mem_closedBall (by rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]; exact ht)

theorem unitBump_eq_zero {t : ℝ} (ht : 2 < |t|) : unitBump t = 0 :=
  unitBump.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact ht.le)

theorem heisenbergBoxBump_eq_one {s : ℝ} (hs : 0 < s) {y : ℝ × ℝ × ℝ}
    (hy : y ∈ heisenbergBox s (s ^ 2)) : heisenbergBoxBump s y = 1 := by
  rw [mem_heisenbergBox] at hy
  have h1 : |y.1 / s| ≤ 1 := by rw [abs_div, abs_of_pos hs, div_le_one hs]; exact hy.1
  have h2 : |y.2.1 / s| ≤ 1 := by rw [abs_div, abs_of_pos hs, div_le_one hs]; exact hy.2.1
  have h3 : |y.2.2 / s ^ 2| ≤ 1 := by
    rw [abs_div, abs_of_pos (pow_pos hs 2), div_le_one (pow_pos hs 2)]; exact hy.2.2
  rw [heisenbergBoxBump, unitBump_eq_one h1, unitBump_eq_one h2, unitBump_eq_one h3]
  ring

theorem heisenbergBoxBump_eq_zero {s : ℝ} (hs : 0 < s) {y : ℝ × ℝ × ℝ}
    (hy : y ∉ heisenbergBox (2 * s) (4 * s ^ 2)) : heisenbergBoxBump s y = 0 := by
  rw [mem_heisenbergBox] at hy
  simp only [not_and_or, not_le] at hy
  rcases hy with h | h | h
  · have : 2 < |y.1 / s| := by rw [abs_div, abs_of_pos hs, lt_div_iff₀ hs]; linarith
    rw [heisenbergBoxBump, unitBump_eq_zero this]
    ring
  · have : 2 < |y.2.1 / s| := by rw [abs_div, abs_of_pos hs, lt_div_iff₀ hs]; linarith
    rw [heisenbergBoxBump, unitBump_eq_zero this]
    ring
  · have : 2 < |y.2.2 / s ^ 2| := by
      rw [abs_div, abs_of_pos (pow_pos hs 2), lt_div_iff₀ (pow_pos hs 2)]; linarith [pow_pos hs 2]
    rw [heisenbergBoxBump, unitBump_eq_zero this]
    ring

theorem heisenbergBoxBump_neg (s : ℝ) (y : ℝ × ℝ × ℝ) :
    heisenbergBoxBump s (-y) = heisenbergBoxBump s y := by
  simp only [heisenbergBoxBump, Prod.fst_neg, Prod.snd_neg, neg_div]
  rw [unitBump.neg, unitBump.neg, unitBump.neg]

theorem hasCompactSupport_heisenbergBoxBump {s : ℝ} (hs : 0 < s) :
    HasCompactSupport (heisenbergBoxBump s) :=
  HasCompactSupport.intro (isCompact_heisenbergBox (2 * s) (4 * s ^ 2)) fun _ hy =>
    heisenbergBoxBump_eq_zero hs hy

theorem integral_heisenbergBoxBump_le {s : ℝ} (hs : 0 < s) :
    ∫ y, heisenbergBoxBump s y ≤ 128 * s ^ 4 := by
  have hm := measurableSet_heisenbergBox (2 * s) (4 * s ^ 2)
  calc ∫ y, heisenbergBoxBump s y ≤ ∫ y, (heisenbergBox (2 * s) (4 * s ^ 2)).indicator 1 y := by
        refine integral_mono_of_nonneg (Eventually.of_forall (heisenbergBoxBump_nonneg s))
          ((integrable_indicator_iff hm).2 (integrableOn_const
            ((isCompact_heisenbergBox _ _).measure_lt_top.ne))) (Eventually.of_forall fun y => ?_)
        by_cases hy : y ∈ heisenbergBox (2 * s) (4 * s ^ 2)
        · rw [indicator_of_mem hy]
          exact heisenbergBoxBump_le_one s y
        · rw [indicator_of_notMem hy, heisenbergBoxBump_eq_zero hs hy]
    _ = 128 * s ^ 4 := by
        rw [integral_indicator_one hm,
          volume_real_heisenbergBox (by positivity) (by positivity)]
        ring

theorem hasCompactSupport_comp_realHeisenbergMul_left {φ : ℝ × ℝ × ℝ → ℝ}
    (hφ : HasCompactSupport φ) (h : ℝ × ℝ × ℝ) :
    HasCompactSupport fun y => φ (realHeisenbergMul h y) := by
  refine HasCompactSupport.intro (hφ.isCompact.image (contDiff_realHeisenbergMul_left (-h)
    (n := 0)).continuous) fun y hy => ?_
  by_contra h0
  exact hy ⟨realHeisenbergMul h y, subset_tsupport φ h0, realHeisenbergMul_neg_left h y⟩

end B0207
