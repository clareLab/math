module

public import B0167.Statements.Main
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.DotProduct

@[expose] public section

namespace B0167

open Finset Matrix

noncomputable section

variable {ι : Type} [Fintype ι]

def rayleighQuotient (M : Matrix ι ι ℝ) (F : ι → ℝ) : ℝ := (F ⬝ᵥ M *ᵥ F) / (F ⬝ᵥ F)

def IsCentred (F : ι → ℝ) : Prop := F ≠ 0 ∧ ∑ i, F i = 0

theorem spectralGap_eq_sInf (M : Matrix ι ι ℝ) :
    spectralGap M = sInf (rayleighQuotient M '' {F | IsCentred F}) := rfl

theorem dotProduct_self_pos {F : ι → ℝ} (hF : F ≠ 0) : 0 < F ⬝ᵥ F := by
  have h0 : 0 ≤ F ⬝ᵥ F := Finset.sum_nonneg fun i _ => mul_self_nonneg (F i)
  exact lt_of_le_of_ne h0 fun h => hF (dotProduct_self_eq_zero.1 h.symm)

theorem rayleighQuotient_smul (M : Matrix ι ι ℝ) (F : ι → ℝ) {c : ℝ} (hc : c ≠ 0) :
    rayleighQuotient M (c • F) = rayleighQuotient M F := by
  have e1 : (c • F) ⬝ᵥ M *ᵥ (c • F) = (c * c) * (F ⬝ᵥ M *ᵥ F) := by
    simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    ring
  have e2 : (c • F) ⬝ᵥ (c • F) = (c * c) * (F ⬝ᵥ F) := by
    simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul]
    ring
  rw [rayleighQuotient, rayleighQuotient, e1, e2, mul_div_mul_left _ _ (mul_ne_zero hc hc)]

def unitSphere : Set (ι → ℝ) := {F | ∑ i, F i = 0 ∧ F ⬝ᵥ F = 1}

theorem isCompact_unitSphere : IsCompact (unitSphere : Set (ι → ℝ)) := by
  have e : (unitSphere : Set (ι → ℝ)) = {F | ∑ i, F i = 0} ∩ {F | F ⬝ᵥ F = 1} := rfl
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · rw [e]
    refine IsClosed.inter (isClosed_eq ?_ continuous_const) (isClosed_eq ?_ continuous_const)
    · exact continuous_finsetSum _ fun i _ => continuous_apply i
    · exact continuous_id.dotProduct continuous_id
  · refine (Metric.isBounded_closedBall (x := (0 : ι → ℝ)) (r := 1)).subset fun F hF => ?_
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have hle : F i * F i ≤ F ⬝ᵥ F :=
      Finset.single_le_sum (f := fun j => F j * F j) (fun j _ => mul_self_nonneg (F j))
        (mem_univ i)
    rw [hF.2] at hle
    rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one]
    nlinarith

theorem smul_mem_unitSphere {F : ι → ℝ} (hF : IsCentred F) :
    (Real.sqrt (F ⬝ᵥ F))⁻¹ • F ∈ (unitSphere : Set (ι → ℝ)) := by
  have hpos := dotProduct_self_pos hF.1
  have hs : 0 < Real.sqrt (F ⬝ᵥ F) := Real.sqrt_pos.2 hpos
  refine ⟨?_, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hF.2, mul_zero]
  · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      ← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

theorem exists_isLeast_rayleighQuotient (M : Matrix ι ι ℝ) (hT : ∃ F : ι → ℝ, IsCentred F) :
    ∃ F₀, IsCentred F₀ ∧ ∀ F, IsCentred F → rayleighQuotient M F₀ ≤ rayleighQuotient M F := by
  obtain ⟨G, hG⟩ := hT
  have hne : (unitSphere : Set (ι → ℝ)).Nonempty := ⟨_, smul_mem_unitSphere hG⟩
  have hcont : ContinuousOn (fun F : ι → ℝ => F ⬝ᵥ M *ᵥ F) unitSphere :=
    (continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)).continuousOn
  obtain ⟨F₀, hF₀, hmin⟩ := isCompact_unitSphere.exists_isMinOn hne hcont
  have hF₀ne : F₀ ≠ 0 := by
    rintro rfl
    have h := hF₀.2
    simp at h
  have hR : ∀ F ∈ (unitSphere : Set (ι → ℝ)), rayleighQuotient M F = F ⬝ᵥ M *ᵥ F := by
    intro F hF
    rw [rayleighQuotient, hF.2, div_one]
  refine ⟨F₀, ⟨hF₀ne, hF₀.1⟩, fun F hF => ?_⟩
  have hs : (Real.sqrt (F ⬝ᵥ F))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.2 (dotProduct_self_pos hF.1)).ne'
  rw [← rayleighQuotient_smul M F hs, hR _ (smul_mem_unitSphere hF), hR _ hF₀]
  exact hmin (smul_mem_unitSphere hF)

theorem spectralGap_eq_of_isLeast {M : Matrix ι ι ℝ} {F₀ : ι → ℝ} (hF₀ : IsCentred F₀)
    (hmin : ∀ F, IsCentred F → rayleighQuotient M F₀ ≤ rayleighQuotient M F) :
    spectralGap M = rayleighQuotient M F₀ := by
  rw [spectralGap_eq_sInf]
  refine IsLeast.csInf_eq ⟨⟨F₀, hF₀, rfl⟩, ?_⟩
  rintro _ ⟨F, hF, rfl⟩
  exact hmin F hF

theorem spectralGap_le (M : Matrix ι ι ℝ) {F : ι → ℝ} (hF : IsCentred F) :
    spectralGap M ≤ rayleighQuotient M F := by
  obtain ⟨F₀, hF₀, hmin⟩ := exists_isLeast_rayleighQuotient M ⟨F, hF⟩
  rw [spectralGap_eq_of_isLeast hF₀ hmin]
  exact hmin F hF

theorem le_spectralGap (M : Matrix ι ι ℝ) (hT : ∃ F : ι → ℝ, IsCentred F) {c : ℝ}
    (h : ∀ F, IsCentred F → c ≤ rayleighQuotient M F) : c ≤ spectralGap M := by
  obtain ⟨F₀, hF₀, hmin⟩ := exists_isLeast_rayleighQuotient M hT
  rw [spectralGap_eq_of_isLeast hF₀ hmin]
  exact h F₀ hF₀

theorem dotProduct_mulVec_comm {M : Matrix ι ι ℝ} (hM : M.IsSymm) (F G : ι → ℝ) :
    F ⬝ᵥ M *ᵥ G = G ⬝ᵥ M *ᵥ F := by
  rw [dotProduct_mulVec, ← hM, vecMul_transpose, hM, dotProduct_comm]

theorem sum_mulVec_eq_zero {M : Matrix ι ι ℝ} (hM : M.IsSymm) (hrow : ∀ i, ∑ j, M i j = 0)
    (F : ι → ℝ) : ∑ i, (M *ᵥ F) i = 0 := by
  simp only [mulVec, dotProduct]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← Finset.sum_mul]
  have h : ∑ i, M i j = ∑ i, M j i := Finset.sum_congr rfl fun i _ => hM.apply j i
  rw [h, hrow j, zero_mul]

theorem eq_zero_of_quadratic_nonneg {a b : ℝ} (h : ∀ t : ℝ, 0 ≤ 2 * t * b + t ^ 2 * a) :
    b = 0 := by
  have hs : 0 < 1 / (|a| + 1) := by positivity
  set s := 1 / (|a| + 1) with hs_def
  have hsa : s * a < 1 := by
    have h1 : s * (|a| + 1) = 1 := by
      rw [hs_def]
      exact one_div_mul_cancel (by positivity)
    have h2 : s * a ≤ s * |a| := mul_le_mul_of_nonneg_left (le_abs_self a) hs.le
    rw [mul_add, mul_one] at h1
    linarith
  have h2 := h (-(s * b))
  have h3 : 0 ≤ s * b ^ 2 * (s * a - 2) := by nlinarith
  have hsb : 0 ≤ s * b ^ 2 := by positivity
  have h4 : s * b ^ 2 ≤ 0 := by
    nlinarith [mul_nonneg hsb (by linarith : (0 : ℝ) ≤ 1 - s * a)]
  have h5 : b ^ 2 ≤ 0 := by
    by_contra hb
    rw [not_le] at hb
    nlinarith [mul_pos hs hb]
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm h5 (sq_nonneg b))

theorem mulVec_eq_smul_of_isLeast {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    (hrow : ∀ i, ∑ j, M i j = 0) {F₀ : ι → ℝ} (hF₀ : IsCentred F₀)
    (hmin : ∀ F, IsCentred F → rayleighQuotient M F₀ ≤ rayleighQuotient M F) :
    M *ᵥ F₀ = rayleighQuotient M F₀ • F₀ := by
  set Γ := rayleighQuotient M F₀ with hΓ
  set H := M *ᵥ F₀ - Γ • F₀ with hH
  have hpos := dotProduct_self_pos hF₀.1
  have hzero : F₀ ⬝ᵥ M *ᵥ F₀ - Γ * (F₀ ⬝ᵥ F₀) = 0 := by
    rw [hΓ, rayleighQuotient, div_mul_cancel₀ _ hpos.ne', sub_self]
  have hsumH : ∑ i, H i = 0 := by
    simp only [hH, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
      ← Finset.mul_sum, sum_mulVec_eq_zero hM hrow, hF₀.2, mul_zero, sub_zero]
  have hquad : ∀ t : ℝ, 0 ≤ 2 * t * (H ⬝ᵥ H) + t ^ 2 * (H ⬝ᵥ M *ᵥ H - Γ * (H ⬝ᵥ H)) := by
    intro t
    have hexp : (F₀ + t • H) ⬝ᵥ M *ᵥ (F₀ + t • H) - Γ * ((F₀ + t • H) ⬝ᵥ (F₀ + t • H)) =
        2 * t * (H ⬝ᵥ H) + t ^ 2 * (H ⬝ᵥ M *ᵥ H - Γ * (H ⬝ᵥ H)) := by
      have hc := dotProduct_mulVec_comm hM F₀ H
      have hHH : H ⬝ᵥ H = H ⬝ᵥ M *ᵥ F₀ - Γ * (H ⬝ᵥ F₀) := by
        rw [hH, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      have hc2 : F₀ ⬝ᵥ H = H ⬝ᵥ F₀ := dotProduct_comm _ _
      simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
        smul_dotProduct, smul_eq_mul]
      linear_combination hzero - 2 * t * hHH + t * hc - Γ * t * hc2
    rw [← hexp]
    by_cases h0 : F₀ + t • H = 0
    · rw [h0]
      simp
    · have hc : IsCentred (F₀ + t • H) := by
        refine ⟨h0, ?_⟩
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hsumH, hF₀.2, mul_zero, add_zero]
      have hle := hmin _ hc
      have hp := dotProduct_self_pos hc.1
      rw [rayleighQuotient, le_div_iff₀ hp] at hle
      linarith
  have hb := eq_zero_of_quadratic_nonneg hquad
  have hH0 : H = 0 := dotProduct_self_eq_zero.1 hb
  rw [hH, sub_eq_zero] at hH0
  exact hH0

theorem exists_eigenvector_spectralGap {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    (hrow : ∀ i, ∑ j, M i j = 0) (hT : ∃ F : ι → ℝ, IsCentred F) :
    ∃ F, IsCentred F ∧ M *ᵥ F = spectralGap M • F := by
  obtain ⟨F₀, hF₀, hmin⟩ := exists_isLeast_rayleighQuotient M hT
  refine ⟨F₀, hF₀, ?_⟩
  rw [spectralGap_eq_of_isLeast hF₀ hmin]
  exact mulVec_eq_smul_of_isLeast hM hrow hF₀ hmin

theorem exists_isCentred_of_ne {i j : ι} (hij : i ≠ j) : ∃ F : ι → ℝ, IsCentred F := by
  classical
  refine ⟨Pi.single i 1 - Pi.single j 1, fun h => ?_, ?_⟩
  · have h1 := congrFun h i
    simp [hij] at h1
  · simp [Finset.sum_sub_distrib]

end

end B0167
