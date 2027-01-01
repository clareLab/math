module

public import B0207.Base.Heisenberg.ColumnDerivative
public import Mathlib.Analysis.Calculus.BumpFunction.Normed

@[expose] public section

namespace B0207

open MeasureTheory Set ComplexConjugate
open scoped ContDiff ComplexOrder

variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

theorem norm_le_sqrt_norm_sum_mul_star (b : Fin 2 → B) (i : Fin 2) :
    ‖b i‖ ≤ Real.sqrt ‖∑ j, b j * star (b j)‖ := by
  have h1 : b i * star (b i) ≤ ∑ j, b j * star (b j) :=
    Finset.single_le_sum (f := fun j => b j * star (b j)) (fun j _ => mul_star_self_nonneg (b j))
      (Finset.mem_univ i)
  have h2 := CStarAlgebra.norm_le_norm_of_le_of_nonneg h1 (mul_star_self_nonneg (b i))
  rw [CStarRing.norm_self_mul_star] at h2
  exact Real.le_sqrt_of_sq_le (by nlinarith [norm_nonneg (b i)])

def IsColumnBound (g : ℝ × ℝ × ℝ → StrongDual ℂ B) (K : ℝ) : Prop :=
  ∀ φ : ℝ × ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) →
    ∀ b : Fin 2 → B, ‖∑ i, horizontalGradient g φ i (b i)‖ ≤
      (K * ∫ x, φ x) * Real.sqrt ‖∑ i, b i * star (b i)‖

noncomputable def columnSupremum (g : ℝ × ℝ × ℝ → StrongDual ℂ B) : ℝ :=
  sInf {K | 0 ≤ K ∧ IsColumnBound g K}

variable {g : ℝ × ℝ × ℝ → StrongDual ℂ B} {L : ℝ}

omit [PartialOrder B] [StarOrderedRing B] in
theorem norm_horizontalGradient_le (hg : Continuous g)
    (hL : ∀ i x t, ‖g (realHeisenbergMul x (horizontalPoint (t • standardBasis i))) - g x‖ ≤
      L * |t|) {φ : ℝ × ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφ0 : ∀ x, 0 ≤ φ x) (i : Fin 2) :
    ‖horizontalGradient g φ i‖ ≤ L * ∫ x, φ x := by
  have h := norm_distributionalDerivative_le hg (hφ.of_le (by exact_mod_cast le_top)) hφc (hL i)
  simp only [abs_of_nonneg (hφ0 _)] at h
  exact h

theorem isColumnBound_two_mul (hg : Continuous g)
    (hL : ∀ i x t, ‖g (realHeisenbergMul x (horizontalPoint (t • standardBasis i))) - g x‖ ≤
      L * |t|) : IsColumnBound g (2 * L) := by
  intro φ hφ hφc hφ0 b
  have k := fun i => norm_horizontalGradient_le hg hL hφ hφc hφ0 i
  have kb := norm_le_sqrt_norm_sum_mul_star b
  rw [Fin.sum_univ_two]
  calc ‖horizontalGradient g φ 0 (b 0) + horizontalGradient g φ 1 (b 1)‖ ≤
        ‖horizontalGradient g φ 0‖ * ‖b 0‖ + ‖horizontalGradient g φ 1‖ * ‖b 1‖ :=
        (norm_add_le _ _).trans (add_le_add ((horizontalGradient g φ 0).le_opNorm _)
          ((horizontalGradient g φ 1).le_opNorm _))
    _ ≤ (L * ∫ x, φ x) * Real.sqrt ‖∑ i, b i * star (b i)‖ +
        (L * ∫ x, φ x) * Real.sqrt ‖∑ i, b i * star (b i)‖ := by
        gcongr
        · exact (norm_nonneg _).trans (k 0)
        · exact k 0
        · exact kb 0
        · exact (norm_nonneg _).trans (k 1)
        · exact k 1
        · exact kb 1
    _ = (2 * L * ∫ x, φ x) * Real.sqrt ‖∑ i, b i * star (b i)‖ := by ring

omit [PartialOrder B] [StarOrderedRing B] in
theorem bddBelow_columnBound : BddBelow {K | 0 ≤ K ∧ IsColumnBound g K} :=
  ⟨0, fun _ hK => hK.1⟩

omit [PartialOrder B] [StarOrderedRing B] in
theorem columnSupremum_le {K : ℝ} (hK : 0 ≤ K) (h : IsColumnBound g K) :
    columnSupremum g ≤ K :=
  csInf_le bddBelow_columnBound ⟨hK, h⟩

theorem columnSupremum_nonneg (hg : Continuous g) (hL0 : 0 ≤ L)
    (hL : ∀ i x t, ‖g (realHeisenbergMul x (horizontalPoint (t • standardBasis i))) - g x‖ ≤
      L * |t|) : 0 ≤ columnSupremum g :=
  le_csInf ⟨2 * L, by positivity, isColumnBound_two_mul hg hL⟩ fun _ hK => hK.1

theorem isColumnBound_columnSupremum (hg : Continuous g) (hL0 : 0 ≤ L)
    (hL : ∀ i x t, ‖g (realHeisenbergMul x (horizontalPoint (t • standardBasis i))) - g x‖ ≤
      L * |t|) : IsColumnBound g (columnSupremum g) := by
  intro φ hφ hφc hφ0 b
  set c := (∫ x, φ x) * Real.sqrt ‖∑ i, b i * star (b i)‖ with hc
  have hc0 : 0 ≤ c := mul_nonneg (integral_nonneg hφ0) (Real.sqrt_nonneg _)
  have hall : ∀ K ∈ {K | 0 ≤ K ∧ IsColumnBound g K},
      ‖∑ i, horizontalGradient g φ i (b i)‖ ≤ K * c := fun K hK => by
    have := hK.2 φ hφ hφc hφ0 b
    rwa [mul_assoc] at this
  rcases hc0.eq_or_lt with h0 | hpos
  · have := hall (2 * L) ⟨by positivity, isColumnBound_two_mul hg hL⟩
    rw [← h0, mul_zero] at this
    rw [mul_assoc, ← hc, ← h0, mul_zero]
    exact this
  · have hle : ‖∑ i, horizontalGradient g φ i (b i)‖ / c ≤ columnSupremum g :=
      le_csInf ⟨2 * L, by positivity, isColumnBound_two_mul hg hL⟩ fun K hK =>
        (div_le_iff₀ hpos).2 (hall K hK)
    rw [mul_assoc, ← hc]
    exact (div_le_iff₀ hpos).1 hle

theorem exists_normed_bump : ∃ φ : ℝ × ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
    (∀ x, 0 ≤ φ x) ∧ ∫ x, φ x = 1 := by
  let β : ContDiffBump (0 : ℝ × ℝ × ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  exact ⟨β.normed volume, β.contDiff_normed, β.hasCompactSupport_normed,
    fun x => β.nonneg_normed x, β.integral_normed⟩

omit [PartialOrder B] [StarOrderedRing B] in
theorem horizontalGradient_smul (c : ℝ) {φ : ℝ × ℝ × ℝ → ℝ} (hφ : Differentiable ℝ φ) :
    horizontalGradient g (c • φ) = c • horizontalGradient g φ := by
  funext i
  exact distributionalDerivative_smul_right _ _ c hφ

theorem exists_near_columnSupremum (hg : Continuous g)
    (hL : ∀ i x t, ‖g (realHeisenbergMul x (horizontalPoint (t • standardBasis i))) - g x‖ ≤
      L * |t|) {δ : ℝ} (hδ : 0 < δ) :
    ∃ φ : ℝ × ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ (∀ x, 0 ≤ φ x) ∧
      ∫ x, φ x = 1 ∧ ∃ u : Fin 2 → B, ∑ i, star (u i) * u i ≤ 1 ∧
        columnSupremum g - δ ≤ (∑ i, horizontalGradient g φ i (star (u i))).re := by
  by_contra hcon
  simp only [not_exists, not_and, not_le] at hcon
  obtain ⟨φ₁, h1, h2, h3, h4⟩ := exists_normed_bump
  have hpos : 0 < columnSupremum g - δ := by
    have := hcon φ₁ h1 h2 h3 h4 0 (by simp)
    simpa using this
  have hbound : IsColumnBound g (columnSupremum g - δ) := by
    intro φ hφ hφc hφ0 b
    set I := ∫ x, φ x with hI
    set c := Real.sqrt ‖∑ i, b i * star (b i)‖ with hc
    set z := ∑ i, horizontalGradient g φ i (b i) with hz
    have hI0 : 0 ≤ I := integral_nonneg hφ0
    have hc0 : 0 ≤ c := Real.sqrt_nonneg _
    rcases hI0.eq_or_lt with hI1 | hI1
    · have k := fun i => norm_horizontalGradient_le hg hL hφ hφc hφ0 i
      rw [← hI, ← hI1, mul_zero] at k
      have : z = 0 := by
        rw [hz, Fin.sum_univ_two, norm_le_zero_iff.1 (k 0), norm_le_zero_iff.1 (k 1)]
        simp
      rw [this, norm_zero]
      exact mul_nonneg (mul_nonneg hpos.le hI0) hc0
    rcases hc0.eq_or_lt with hc1 | hc1
    · have hb : ∀ i, b i = 0 := fun i =>
        norm_le_zero_iff.1 ((norm_le_sqrt_norm_sum_mul_star b i).trans hc1.symm.le)
      have : z = 0 := by simp [hz, hb]
      rw [this, norm_zero]
      exact mul_nonneg (mul_nonneg hpos.le hI0) hc0
    by_cases hz0 : z = 0
    · rw [hz0, norm_zero]
      exact mul_nonneg (mul_nonneg hpos.le hI0) hc0
    have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz0
    set μ : ℂ := conj z / ((‖z‖ : ℂ) * (c : ℂ)) with hμ
    set w : Fin 2 → B := fun i => μ • b i with hw
    have hφ' : ContDiff ℝ ∞ (I⁻¹ • φ) := hφ.const_smul I⁻¹
    have hφc' : HasCompactSupport (I⁻¹ • φ) := hφc.mono (Function.support_const_smul_subset _ _)
    have hφ0' : ∀ x, 0 ≤ (I⁻¹ • φ) x := fun x => mul_nonneg (inv_nonneg.2 hI0) (hφ0 x)
    have hφ1' : ∫ x, (I⁻¹ • φ) x = 1 := by
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [integral_const_mul, ← hI, inv_mul_cancel₀ hI1.ne']
    have hμabs : ‖μ‖ = c⁻¹ := by
      rw [hμ, norm_div, Complex.norm_conj, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg hc0]
      field_simp
    have hsum : ∑ i, star (star (w i)) * star (w i) = ((c⁻¹ ^ 2 : ℝ) : ℂ) •
        ∑ i, b i * star (b i) := by
      simp only [star_star, hw, star_smul, smul_mul_smul_comm, Finset.smul_sum]
      congr 1
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hμabs]
    have hu : ∑ i, star (star (w i)) * star (w i) ≤ 1 := by
      have hnn : 0 ≤ ∑ i, star (star (w i)) * star (w i) :=
        Finset.sum_nonneg fun i _ => star_mul_self_nonneg _
      refine (CStarAlgebra.norm_le_one_iff_of_nonneg _ hnn).1 ?_
      rw [hsum, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hcc : c ^ 2 = ‖∑ i, b i * star (b i)‖ := Real.sq_sqrt (norm_nonneg _)
      rw [← hcc]
      field_simp
      exact le_rfl
    have hval : ∑ i, horizontalGradient g (I⁻¹ • φ) i (star (star (w i))) =
        ((‖z‖ / (I * c) : ℝ) : ℂ) := by
      rw [horizontalGradient_smul _ (hφ.differentiable (by simp))]
      simp only [star_star, hw, Pi.smul_apply, map_smul, smul_eq_mul]
      have e1 : ∀ i, μ * (I⁻¹ • horizontalGradient g φ i) (b i) =
          ((I⁻¹ : ℝ) : ℂ) * (μ * horizontalGradient g φ i (b i)) := fun i => by
        show μ * (I⁻¹ • horizontalGradient g φ i (b i)) = _
        rw [Complex.real_smul]
        ring
      simp only [e1]
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← hz, hμ]
      have hzc : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast hzn.ne'
      have hcc : (c : ℂ) ≠ 0 := by exact_mod_cast hc1.ne'
      have hIc : (I : ℂ) ≠ 0 := by exact_mod_cast hI1.ne'
      have e2 : ((I⁻¹ : ℝ) : ℂ) * (conj z / ((‖z‖ : ℂ) * c) * z) =
          (conj z * z) / ((‖z‖ : ℂ) * c * I) := by
        push_cast
        field_simp
      rw [e2, Complex.conj_mul']
      push_cast
      field_simp
    have hlt := hcon (I⁻¹ • φ) hφ' hφc' hφ0' hφ1' (fun i => star (w i)) hu
    rw [hval, Complex.ofReal_re, div_lt_iff₀ (mul_pos hI1 hc1)] at hlt
    rw [mul_assoc]
    exact hlt.le
  have := columnSupremum_le hpos.le hbound
  linarith

end B0207
