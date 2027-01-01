module

public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.LinearPMap

@[expose] public section

namespace B0207

noncomputable section

open scoped RealInnerProductSpace

variable {ι : Type*}

def finsuppLOneNorm (w : ι →₀ ℝ) : ℝ :=
  ∑ p ∈ w.support, |w p|

theorem finsuppLOneNorm_eq_sum {w : ι →₀ ℝ} {s : Finset ι} (hs : w.support ⊆ s) :
    finsuppLOneNorm w = ∑ p ∈ s, |w p| := by
  classical
  refine Finset.sum_subset hs fun p _ hp => ?_
  rw [Finsupp.notMem_support_iff.mp hp, abs_zero]

theorem finsuppLOneNorm_nonneg (w : ι →₀ ℝ) : 0 ≤ finsuppLOneNorm w :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem finsuppLOneNorm_add_le (w w' : ι →₀ ℝ) :
    finsuppLOneNorm (w + w') ≤ finsuppLOneNorm w + finsuppLOneNorm w' := by
  classical
  set s := w.support ∪ w'.support
  rw [finsuppLOneNorm_eq_sum (s := s) Finsupp.support_add,
    finsuppLOneNorm_eq_sum (s := s) Finset.subset_union_left,
    finsuppLOneNorm_eq_sum (s := s) Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun p _ => by rw [Finsupp.add_apply]; exact abs_add_le _ _

theorem finsuppLOneNorm_smul (c : ℝ) (w : ι →₀ ℝ) :
    finsuppLOneNorm (c • w) = |c| * finsuppLOneNorm w := by
  classical
  rw [finsuppLOneNorm_eq_sum (s := w.support) Finsupp.support_smul, finsuppLOneNorm,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => by rw [Finsupp.smul_apply, smul_eq_mul, abs_mul]

theorem finsuppLOneNorm_zero : finsuppLOneNorm (0 : ι →₀ ℝ) = 0 := by
  simp [finsuppLOneNorm]

theorem finsuppLOneNorm_single (p : ι) (c : ℝ) : finsuppLOneNorm (Finsupp.single p c) = |c| := by
  classical
  rw [finsuppLOneNorm_eq_sum (s := {p}) Finsupp.support_single_subset, Finset.sum_singleton,
    Finsupp.single_eq_same]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem norm_linearCombination_sq (v : ι → H) (w : ι →₀ ℝ) :
    ‖Finsupp.linearCombination ℝ v w‖ ^ 2 =
      ∑ p ∈ w.support, ∑ q ∈ w.support, w p * w q * ⟪v p, v q⟫ := by
  rw [← real_inner_self_eq_norm_sq, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [real_inner_smul_left, real_inner_smul_right]
  ring

variable {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℝ H']

theorem norm_linearCombination_sq_le (v : ι → H) (v' : ι → H') {C : ℝ}
    (hC : ∀ p q, |⟪v p, v q⟫ - ⟪v' p, v' q⟫| ≤ C) (w : ι →₀ ℝ) :
    ‖Finsupp.linearCombination ℝ v w‖ ^ 2 ≤
      ‖Finsupp.linearCombination ℝ v' w‖ ^ 2 + C * finsuppLOneNorm w ^ 2 := by
  rw [norm_linearCombination_sq, norm_linearCombination_sq, finsuppLOneNorm, sq,
    Finset.sum_mul_sum, Finset.mul_sum, ← sub_le_iff_le_add', ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun q _ => ?_
  have h := hC p q
  have hpq : 0 ≤ |w p| * |w q| := by positivity
  calc w p * w q * ⟪v p, v q⟫ - w p * w q * ⟪v' p, v' q⟫ =
        w p * w q * (⟪v p, v q⟫ - ⟪v' p, v' q⟫) := by ring
    _ ≤ |w p * w q * (⟪v p, v q⟫ - ⟪v' p, v' q⟫)| := le_abs_self _
    _ = |w p| * |w q| * |⟪v p, v q⟫ - ⟪v' p, v' q⟫| := by rw [abs_mul, abs_mul]
    _ ≤ |w p| * |w q| * C := mul_le_mul_of_nonneg_left h hpq
    _ = C * (|w p| * |w q|) := by ring

theorem exists_transfer [CompleteSpace H'] (v : ι → H) (v' : ι → H') {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ p q, |⟪v p, v q⟫ - ⟪v' p, v' q⟫| ≤ C) (a : H) :
    ∃ a' : H', ‖a'‖ ≤ ‖a‖ ∧ ∀ p, |⟪a, v p⟫ - ⟪a', v' p⟫| ≤ Real.sqrt C * ‖a‖ := by
  classical
  set N : H' × (ι →₀ ℝ) → ℝ := fun z => ‖a‖ * (‖z.1‖ + Real.sqrt C * finsuppLOneNorm z.2)
  have hN0 : ∀ z, 0 ≤ N z := fun z => by
    have := finsuppLOneNorm_nonneg z.2
    positivity
  set L : (ι →₀ ℝ) →ₗ[ℝ] H' × (ι →₀ ℝ) :=
    LinearMap.prod (Finsupp.linearCombination ℝ v') LinearMap.id
  have hinj : Function.Injective L := fun w w' h => congrArg Prod.snd h
  set φ : (ι →₀ ℝ) →ₗ[ℝ] ℝ :=
    (innerSL ℝ a).toLinearMap ∘ₗ Finsupp.linearCombination ℝ v
  let f : H' × (ι →₀ ℝ) →ₗ.[ℝ] ℝ :=
    ⟨LinearMap.range L, φ ∘ₗ (LinearEquiv.ofInjective L hinj).symm.toLinearMap⟩
  have hfL : ∀ w, f ⟨L w, w, rfl⟩ = φ w := by
    intro w
    have : (LinearEquiv.ofInjective L hinj).symm ⟨L w, w, rfl⟩ = w := by
      rw [LinearEquiv.symm_apply_eq]
      rfl
    change φ ((LinearEquiv.ofInjective L hinj).symm ⟨L w, w, rfl⟩) = φ w
    rw [this]
  obtain ⟨g, hgf, hgN⟩ := exists_extension_of_le_sublinear f N
    (fun c hc z => by
      simp only [N, Prod.smul_fst, Prod.smul_snd, norm_smul, finsuppLOneNorm_smul,
        Real.norm_eq_abs, abs_of_pos hc]
      ring)
    (fun z z' => by
      simp only [N, Prod.fst_add, Prod.snd_add]
      have h1 := norm_add_le z.1 z'.1
      have h2 := finsuppLOneNorm_add_le z.2 z'.2
      have h3 := Real.sqrt_nonneg C
      have h4 := norm_nonneg a
      have h5 : Real.sqrt C * finsuppLOneNorm (z.2 + z'.2) ≤
          Real.sqrt C * (finsuppLOneNorm z.2 + finsuppLOneNorm z'.2) :=
        mul_le_mul_of_nonneg_left h2 h3
      nlinarith [mul_le_mul_of_nonneg_left (add_le_add h1 h5) h4])
    (by
      rintro ⟨z, w, rfl⟩
      rw [hfL]
      have hL1 : (L w).1 = Finsupp.linearCombination ℝ v' w := rfl
      have hL2 : (L w).2 = w := rfl
      have hφ : φ w = ⟪a, Finsupp.linearCombination ℝ v w⟫ := rfl
      simp only [N]
      rw [hL1, hL2, hφ]
      refine (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg a))
      have hsq := norm_linearCombination_sq_le v v' hC w
      have hs := Real.sq_sqrt hC0
      have hl := finsuppLOneNorm_nonneg w
      have hB0 : 0 ≤ ‖Finsupp.linearCombination ℝ v' w‖ + Real.sqrt C * finsuppLOneNorm w := by
        positivity
      by_contra hlt
      push Not at hlt
      have h3 : 0 ≤ ‖Finsupp.linearCombination ℝ v' w‖ * Real.sqrt C * finsuppLOneNorm w := by
        positivity
      have h4 := mul_self_lt_mul_self hB0 hlt
      nlinarith [h3, h4, hs, hsq,
        norm_nonneg (Finsupp.linearCombination ℝ v' w)])
  have hg : ∀ w, g (L w) = φ w := fun w => by
    rw [← hfL w]
    exact hgf ⟨L w, w, rfl⟩
  have hbound : ∀ h : H', ‖(g ∘ₗ LinearMap.inl ℝ H' (ι →₀ ℝ)) h‖ ≤ ‖a‖ * ‖h‖ := by
    intro h
    have h1 := hgN (h, 0)
    have h2 := hgN (-h, 0)
    have e : g (-h, 0) = -g (h, 0) := by
      rw [show ((-h, 0) : H' × (ι →₀ ℝ)) = -(h, 0) by simp, map_neg]
    rw [e] at h2
    simp only [N, norm_neg, finsuppLOneNorm_zero, mul_zero, add_zero] at h1 h2
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.inl_apply]; linarith,
      h1⟩
  set a' := (InnerProductSpace.toDual ℝ H').symm
    ((g ∘ₗ LinearMap.inl ℝ H' (ι →₀ ℝ)).mkContinuous ‖a‖ hbound)
  have ha' : ∀ h, ⟪a', h⟫ = g (h, 0) := fun h => by
    rw [InnerProductSpace.toDual_symm_apply, LinearMap.mkContinuous_apply]
    rfl
  refine ⟨a', ?_, fun p => ?_⟩
  · rw [LinearIsometryEquiv.norm_map]
    exact LinearMap.mkContinuous_norm_le _ (norm_nonneg a) _
  · set w := Finsupp.single p (1 : ℝ)
    have hLw : L w = (v' p, 0) + (0, w) := by
      simp [L, w, Finsupp.linearCombination_single]
    have hφw : φ w = ⟪a, v p⟫ := by
      simp [φ, w, Finsupp.linearCombination_single]
    have key := hg w
    rw [hLw, map_add, hφw, ← ha'] at key
    have h1 := hgN (0, w)
    have h2 := hgN (0, -w)
    have e : g (0, -w) = -g (0, w) := by
      rw [show ((0, -w) : H' × (ι →₀ ℝ)) = -(0, w) by simp, map_neg]
    rw [e] at h2
    have hw1 : finsuppLOneNorm w = 1 := by simp [w, finsuppLOneNorm_single]
    have hw2 : finsuppLOneNorm (-w) = 1 := by
      rw [show -w = Finsupp.single p (-1) by simp [w], finsuppLOneNorm_single, abs_neg, abs_one]
    simp only [N, norm_zero, zero_add, hw1, hw2, mul_one] at h1 h2
    rw [← key, abs_le]
    constructor <;> nlinarith

end

end B0207
