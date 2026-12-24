module

public import B0049.Cone.Main
public import B0084.Cone.Minimizer
public import B0084.Cone.NormalConeEquality
public import B0084.OneDim.Symmetric

@[expose] public section

namespace B0084

open MeasureTheory ProbabilityTheory Real Set Filter Topology B0049
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem exists_sector_of_arcsin_eq_pi_mul_gaussianMass {N : ℕ} [NeZero N] (u : Fin N → E)
    (hu : ∀ j, ‖u j‖ = 1) (hdist : ∀ i j, i ≠ j → u i ≠ u j)
    (hp : 0 < gaussianMass (polyCone u)) (hm1 : ‖scaledFirstMoment (polyCone u)‖ < 1)
    (hdef : arcsin ‖scaledFirstMoment (polyCone u)‖ = π * gaussianMass (polyCone u)) :
    ∃ n e : E, ‖n‖ = 1 ∧ ‖e‖ = 1 ∧ ⟪n, e⟫ = 0 ∧ ∃ k : ℝ, 0 < k ∧
      polyCone u = {y | k * |⟪e, y⟫| ≤ ⟪n, y⟫} := by
  classical
  have hmin : ∀ v : Fin N → E, (∀ j, ‖v j‖ = 1) →
      arcsinDeficit (polyCone u) ≤ arcsinDeficit (polyCone v) := fun v hv ↦ by
    rw [show arcsinDeficit (polyCone u) = 0 from sub_eq_zero.2 hdef]
    exact arcsinDeficit_polyCone_nonneg N (Nat.pos_of_neZero N) v hv
  obtain ⟨n, a, hn, hKa, hbn, hm0, hh, hzero, hnull, hFOC, hsumI, hsumZ⟩ :=
    exists_epigraphCone_of_minimizer u hu hdist hp hm1 hmin
  set m := ‖scaledFirstMoment (polyCone u)‖
  have hS : 0 < √(2 * π) := Real.sqrt_pos.2 (by positivity)
  have hθ0 : 0 < arcsin m := arcsin_pos.2 hm0
  have hθ1 : arcsin m < π / 2 := arcsin_lt_pi_div_two.2 hm1
  have hG := sector_moment hθ0 hθ1
  rw [cos_arcsin, sin_arcsin (by linarith) hm1.le] at hG
  set ER := ∫ z, mills (√(1 - m ^ 2) * |z|) ∂gaussianReal 0 1
  have hle : ∀ j, ∫ x in normalCone a (a j), phi (supportFun a x) * mills (supportFun a x)
      ∂stdGaussian (ℝ ∙ n)ᗮ ≤
      (∫ x in normalCone a (a j), phi (supportFun a x) ∂stdGaussian (ℝ ∙ n)ᗮ) * ER :=
    fun j ↦ normalCone_bound a j hm0 hm1 hh hnull (hFOC j)
  have hπ := pi_pos
  have htot : ∑ j, (∫ x in normalCone a (a j), phi (supportFun a x)
      ∂stdGaussian (ℝ ∙ n)ᗮ) * ER = ∑ j, ∫ x in normalCone a (a j),
        phi (supportFun a x) * mills (supportFun a x) ∂stdGaussian (ℝ ∙ n)ᗮ := by
    rw [← Finset.sum_mul, ← hsumZ, ← hsumI, hG, hdef]
    field_simp
  have hall := (Finset.sum_eq_sum_iff_of_le fun j _ ↦ hle j).1 htot.symm
  obtain ⟨j, hZj⟩ : ∃ j, 0 < ∫ x in normalCone a (a j), phi (supportFun a x)
      ∂stdGaussian (ℝ ∙ n)ᗮ := by
    by_contra hcon
    push Not at hcon
    have h1 : ∑ j, ∫ x in normalCone a (a j), phi (supportFun a x)
        ∂stdGaussian (ℝ ∙ n)ᗮ ≤ 0 := Finset.sum_nonpos fun j _ ↦ hcon j
    rw [← hsumZ] at h1
    have h2 : 0 < m / √(2 * π) := div_pos hm0 hS
    linarith
  obtain ⟨hα0, hr⟩ := eq_zero_of_normalCone_eq a j hm0 hm1 hh hnull (hFOC j) hZj
    (hall j (Finset.mem_univ j))
  have hαn : ‖a j‖ ≠ 0 := norm_ne_zero_iff.2 hα0
  have hmul : ∀ l, a l = (⟪a l, a j⟫ / ‖a j‖ ^ 2) • a j := by
    intro l
    refine sub_eq_zero.1 (hr _ ?_ ?_)
    · rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        div_mul_cancel₀ _ (pow_ne_zero 2 hαn), sub_self]
    · intro x hx hxα
      have hsx : supportFun a x = 0 := by
        rw [supportFun_eq_of_mem_normalCone ⟨j, rfl⟩ hx]
        exact hxα
      rw [inner_sub_left, real_inner_smul_left, hzero x hsx l, hxα, mul_zero, sub_zero]
  obtain ⟨ê, hêdef⟩ : ∃ ê : (ℝ ∙ n)ᗮ, ê = ‖a j‖⁻¹ • a j := ⟨_, rfl⟩
  have hê : ‖ê‖ = 1 := by rw [hêdef, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hαn]
  have hêê : ⟪ê, ê⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hê, one_pow]
  have hαê : ⟪a j, ê⟫ = ‖a j‖ := by
    rw [hêdef, real_inner_smul_right, real_inner_self_eq_norm_sq, pow_two, ← mul_assoc,
      inv_mul_cancel₀ hαn, one_mul]
  obtain ⟨b, hbdef⟩ : ∃ b : Fin N → ℝ, b = fun l ↦ ⟪a l, a j⟫ / ‖a j‖ ^ 2 * ‖a j‖ :=
    ⟨_, rfl⟩
  have hab : ∀ l, a l = b l • ê := by
    intro l
    simp only [hbdef]
    rw [hêdef, smul_smul, mul_assoc, mul_inv_cancel₀ hαn, mul_one]
    exact hmul l
  obtain ⟨lP, -, hlP⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty b
  obtain ⟨lQ, -, hlQ⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty b
  set P := Finset.univ.sup' Finset.univ_nonempty b
  set Q := Finset.univ.inf' Finset.univ_nonempty b
  have hbP : ∀ l, b l ≤ P := fun l ↦ Finset.le_sup' b (Finset.mem_univ l)
  have hbQ : ∀ l, Q ≤ b l := fun l ↦ Finset.inf'_le b (Finset.mem_univ l)
  have hsupp : ∀ x, supportFun a x = max (P * ⟪ê, x⟫) (Q * ⟪ê, x⟫) := by
    intro x
    refine le_antisymm ((supportFun_le_iff a x _).2 fun l ↦ ?_) (max_le ?_ ?_)
    · rw [hab l, real_inner_smul_left]
      rcases le_total 0 ⟪ê, x⟫ with h | h
      · exact le_max_of_le_left (mul_le_mul_of_nonneg_right (hbP l) h)
      · exact le_max_of_le_right (mul_le_mul_of_nonpos_right (hbQ l) h)
    · have h1 := inner_le_supportFun a x lP
      rwa [hab lP, real_inner_smul_left, ← hlP] at h1
    · have h1 := inner_le_supportFun a x lQ
      rwa [hab lQ, real_inner_smul_left, ← hlQ] at h1
  have hQP : Q ≤ P := (hbQ j).trans (hbP j)
  have hPpos : 0 < P := by
    have h1 : supportFun a ê ≠ 0 := fun h0 ↦ by
      have h2 := hzero ê h0 j
      rw [hαê] at h2
      exact hαn h2
    have h2 := lt_of_le_of_ne (hh ê) (Ne.symm h1)
    rwa [hsupp, hêê, mul_one, mul_one, max_eq_left hQP] at h2
  have hQneg : Q < 0 := by
    have h1 : supportFun a (-ê) ≠ 0 := fun h0 ↦ by
      have h2 := hzero (-ê) h0 j
      rw [inner_neg_right, hαê, neg_eq_zero] at h2
      exact hαn h2
    have h2 := lt_of_le_of_ne (hh (-ê)) (Ne.symm h1)
    rw [hsupp, inner_neg_right, hêê, mul_neg_one, mul_neg_one,
      max_eq_right (neg_le_neg hQP)] at h2
    linarith
  have hên : ⟪(ê : E), n⟫ = 0 := by
    rw [real_inner_comm]
    exact inner_orthogonal ê
  have hcomp : ∫ x, tail (supportFun a x) * ⟪ê, x⟫ ∂stdGaussian (ℝ ∙ n)ᗮ = 0 := by
    have h1 : ⟪(ê : E), scaledFirstMoment (polyCone u)⟫ = 0 := by
      rw [hbn, real_inner_smul_right, hên, mul_zero]
    rw [← hKa, scaledFirstMoment_epigraphCone hn a, real_inner_smul_right,
      ← integral_inner (integrable_epigraphCone_integrand a) (ê : E)] at h1
    have h2 : ∫ x, ⟪(ê : E), phi (supportFun a x) • n + tail (supportFun a x) • (x : E)⟫
        ∂stdGaussian (ℝ ∙ n)ᗮ = ∫ x, tail (supportFun a x) * ⟪ê, x⟫ ∂stdGaussian (ℝ ∙ n)ᗮ := by
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp only
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hên, mul_zero,
        zero_add, Submodule.coe_inner]
    rw [h2] at h1
    exact (mul_eq_zero.1 h1).resolve_left hS.ne'
  have hτ : ∫ t, tail (max (P * t) (Q * t)) * t ∂gaussianReal 0 1 = 0 := by
    have h1 := integral_comp_inner ê (ψ := fun t ↦ tail (max (P * t) (Q * t)) * t)
      ((continuous_tail.comp ((continuous_const.mul continuous_id).max
        (continuous_const.mul continuous_id))).mul continuous_id).stronglyMeasurable
    simp only [hê, one_mul] at h1
    rw [← h1]
    calc _ = ∫ x, tail (supportFun a x) * ⟪ê, x⟫ ∂stdGaussian (ℝ ∙ n)ᗮ :=
          integral_congr_ae (ae_of_all _ fun x ↦ by simp only [hsupp])
      _ = 0 := hcomp
  have hsym : P = -Q := eq_neg_of_integral_tail_max hPpos hQneg hτ
  have hQP' : Q = -P := by linarith
  have hbabs : ∀ l, |b l| ≤ P := fun l ↦ abs_le.2 ⟨by linarith [hbQ l], hbP l⟩
  have hmemK : ∀ y, y ∈ polyCone u ↔ ∀ l, b l * ⟪(ê : E), y⟫ ≤ ⟪n, y⟫ := by
    intro y
    rw [← hKa]
    show (∀ l, 0 ≤ ⟪n - (a l : E), y⟫) ↔ _
    refine forall_congr' fun l ↦ ?_
    rw [hab l, Submodule.coe_smul, inner_sub_left, real_inner_smul_left, sub_nonneg]
  refine ⟨n, (ê : E), hn, by rw [Submodule.norm_coe]; exact hê, inner_orthogonal ê, P, hPpos, ?_⟩
  ext y
  rw [hmemK y]
  show _ ↔ P * |⟪(ê : E), y⟫| ≤ ⟪n, y⟫
  constructor
  · intro h
    have h1 := h lP
    have h2 := h lQ
    rw [← hlP] at h1
    rw [← hlQ, hQP'] at h2
    rcases abs_cases ⟪(ê : E), y⟫ with ⟨h3, -⟩ | ⟨h3, -⟩ <;> rw [h3] <;> nlinarith
  · intro h l
    calc b l * ⟪(ê : E), y⟫ ≤ |b l * ⟪(ê : E), y⟫| := le_abs_self _
      _ = |b l| * |⟪(ê : E), y⟫| := abs_mul _ _
      _ ≤ P * |⟪(ê : E), y⟫| := mul_le_mul_of_nonneg_right (hbabs l) (abs_nonneg _)
      _ ≤ ⟪n, y⟫ := h

end B0084
