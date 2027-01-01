module

public import B0194.Rank.CenterColumns
public import B0194.Rank.OrbitMatrix
public import B0194.Rank.ProjectionField

@[expose] public noncomputable section

namespace B0194

open ContinuousLinearMap InvariantSubspace
open scoped InnerProductSpace InnerProduct Classical

variable {ι κ μ G : Type*} [Group G] [Fintype ι] [Fintype κ] [Fintype μ]
  {k : Subfield ℂ}

omit [Group G] in
theorem vectorOf_apply (p : MonoidAlgebra ℂ G) (g : G) : (vectorOf p : G → ℂ) g = p.coeff g := by
  rw [vectorOf, Finsupp.sum, lp.coeFn_sum, Finset.sum_apply]
  by_cases h : g ∈ p.coeff.support
  · rw [Finset.sum_eq_single_of_mem g h]
    · simp [lp.single_apply]
    · intro b _ hb
      simp [lp.single_apply, Ne.symm hb]
  · have he := Finsupp.notMem_support_iff.mp h
    rw [he]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hn : g ≠ b := fun he => h (he ▸ hb)
    simp [lp.single_apply, hn]

theorem coeff_toComplex (p : MonoidAlgebra k G) (g : G) :
    (toComplex k p).coeff g = (p.coeff g : ℂ) := by
  rw [toComplex, MonoidAlgebra.coeff_map, Finsupp.mapRange_apply]
  rfl

theorem hasCoefficientsIn_iff {α β : Type*} [d : DecidableEq α] (T : L2 α →L[ℂ] L2 β) :
    HasCoefficientsIn k T ↔ ∀ i j, (T (lp.single 2 j 1) : β → ℂ) i ∈ k := by
  cases Subsingleton.elim d (Classical.typeDecidableEq α)
  rfl

theorem hasCoefficientsIn_convolve (A : Matrix ι κ (MonoidAlgebra k G)) :
    HasCoefficientsIn k (convolveCLM (A.map (toComplex k))) := by
  rw [hasCoefficientsIn_iff]
  rintro ⟨i, g⟩ ⟨j, h⟩
  have he : lp.single 2 (j, h) (1 : ℂ) =
      rightTranslate h⁻¹ (lp.single 2 (j, 1) (1 : ℂ)) := by
    rw [rightTranslate_single, inv_inv, one_mul]
  rw [he, convolveCLM_commutes, rightTranslate_apply, convolveCLM_single_one, Matrix.map_apply,
    coeff_toComplex]
  exact Subtype.property _

variable [Fintype G]

theorem hasCoefficientsIn_projectedKernel (hk : IsConjugationStable k)
    (A : Matrix ι κ (MonoidAlgebra k G)) (B : Matrix ι μ (MonoidAlgebra k G)) :
    HasCoefficientsIn k
      (projectedKernel (A.map (toComplex k)) (B.map (toComplex k))).1ᗮ.starProjection := by
  let Y := closedRange (B.map (toComplex k))
  let T := Y.1ᗮ.starProjection ∘L convolveCLM (A.map (toComplex k))
  have hy : HasCoefficientsIn k Y.1.starProjection :=
    (hasCoefficientsIn_convolve B).rangeProjection hk
  have ho : HasCoefficientsIn k Y.1ᗮ.starProjection := by
    intro i j
    rw [Submodule.starProjection_orthogonal_val, lp.coeFn_sub, Pi.sub_apply]
    apply k.sub_mem _ (hy i j)
    by_cases h : i = j <;> simp [lp.single_apply, h]
  have ht : HasCoefficientsIn k T := ho.comp (hasCoefficientsIn_convolve A)
  have he : (projectedKernel (A.map (toComplex k)) (B.map (toComplex k))).1 = T.ker := by
    ext x
    rw [mem_projectedKernel_iff]
    change convolveCLM _ x ∈ Y.1 ↔ Y.1ᗮ.starProjection (convolveCLM _ x) = 0
    rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal]
  have hs : (projectedKernel (A.map (toComplex k)) (B.map (toComplex k))).1ᗮ =
      (T†).range.topologicalClosure := by rw [he, orthogonal_ker]
  rw [ContinuousLinearMap.ext (starProjection_eq_of_eq hs)]
  exact (ht.adjoint hk).rangeProjection hk

theorem centerDimension_mem_of_finite (X : InvariantSubspace (Fin 1) G)
    (hx : HasCoefficientsIn k X.1.starProjection) :
    centerDimension X.1.starProjection ∈ centerTraceGroup k G := by
  let T := X.1.starProjection
  have ht : CommutesWithRightTranslations T := starProjection_commutes _ X.2.2
  obtain ⟨A, ha⟩ := exists_convolution_of_finite_columns T ht fun _ => Set.toFinite _
  have hx' := (hasCoefficientsIn_iff T).mp hx
  let f : G → k := fun g => ⟨_, hx' (0, g) (0, 1)⟩
  let p : MonoidAlgebra k G :=
    MonoidAlgebra.ofCoeff (Finsupp.ofSupportFinite f (Set.toFinite _))
  let x : L2 (Fin 1 × G) := lp.single 2 (0, 1) (1 : ℂ)
  have he (g : G) : (p.coeff g : ℂ) = (T x : Fin 1 × G → ℂ) (0, g) := rfl
  have hp : toComplex k p = A 0 0 := by
    ext g
    rw [coeff_toComplex, he, ha]
    exact convolveCLM_single_one _ _ _ _
  have hid : A * A = A := by
    refine Matrix.ext fun i j => ?_
    ext g
    rw [← convolveCLM_single_one (inst := inferInstance) (A * A),
      ← convolveCLM_single_one (inst := inferInstance) A, convolveCLM_mul,
      ContinuousLinearMap.comp_apply, ← ha]
    have hh (z) : T (T z) = T z :=
      Submodule.starProjection_eq_self_iff.mpr (X.1.starProjection_apply_mem z)
    rw [hh]
  apply AddSubgroup.subset_closure
  refine ⟨⊤, p, inferInstance, fun _ _ => trivial, ?_, ?_, ?_⟩
  · have h : toComplex k (p * p) = toComplex k p := by
      change toComplexHom k G (p * p) = _
      rw [map_mul]
      change toComplex k p * toComplex k p = _
      rw [hp]
      simpa only [Matrix.mul_apply, Fin.sum_univ_one] using congrArg (fun M => M 0 0) hid
    ext g
    rw [← coeff_toComplex, ← coeff_toComplex, h]
  · intro g
    rw [he, he, ← apply_single_translate ht 0 0 g]
    change (T (lp.single 2 (0, g) 1) : Fin 1 × G → ℂ) (0, 1) = _
    rw [← inner_single_one_left, ← Submodule.inner_starProjection_left_eq_right,
      ← inner_conj_symm, inner_single_one_left]
    rfl
  · have hv : component 0 (T x) = vectorOf (toComplex k p) := by
      refine lp.ext (funext fun g => ?_)
      rw [vectorOf_apply, coeff_toComplex, he]
      rfl
    rw [centerDimension, Fin.sum_univ_one]
    rw [← hv]
    congr!

theorem centerValuedAtiyah_finite (hk : IsConjugationStable k) :
    CenterValuedAtiyah k G := by
  apply centerValuedAtiyah_of_projected_line
  intro m n A B
  let X := projectedKernel (A.map (toComplex k)) (B.map (toComplex k))
  exact centerDimension_mem_of_finite
    ⟨X.1ᗮ, Submodule.isClosed_orthogonal _, X.2.2.orthogonal⟩
    (hasCoefficientsIn_projectedKernel hk A B)

end B0194
