module

public import B0060.Basic.States
public import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.Topology.Algebra.LinearMapCompletion

@[expose] public section

namespace B0060

open scoped TensorProduct InnerProductSpace ComplexOrder
open UniformSpace

universe u v

section Completion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem completion_mul (S T : E →L[ℂ] E) : (S * T).completion = S.completion * T.completion := by
  ext x
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih x => simp [ContinuousLinearMap.completion_apply_coe]

theorem completion_one : (1 : E →L[ℂ] E).completion = 1 := by
  ext x
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih x => simp [ContinuousLinearMap.completion_apply_coe]

theorem completion_add (S T : E →L[ℂ] E) : (S + T).completion = S.completion + T.completion := by
  ext x
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih x => simp [ContinuousLinearMap.completion_apply_coe, Completion.coe_add]

theorem completion_zero : (0 : E →L[ℂ] E).completion = 0 := by
  ext x
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih x => simp [ContinuousLinearMap.completion_apply_coe]

theorem completion_smul (c : ℂ) (T : E →L[ℂ] E) : (c • T).completion = c • T.completion := by
  ext x
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih x => simp [ContinuousLinearMap.completion_apply_coe, Completion.coe_smul]

theorem star_completion (S T : E →L[ℂ] E) (h : ∀ x y, ⟪S x, y⟫_ℂ = ⟪x, T y⟫_ℂ) :
    star T.completion = S.completion := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  refine ((ContinuousLinearMap.eq_adjoint_iff S.completion T.completion).mpr ?_).symm
  intro x y
  induction x, y using Completion.induction_on₂ with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih x y => simp only [ContinuousLinearMap.completion_apply_coe, Completion.inner_coe, h]

end Completion

section Tensor

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup K]
  [InnerProductSpace ℂ K]

theorem inner_rTensor (S T : H →L[ℂ] H) (h : ∀ a b, ⟪S a, b⟫_ℂ = ⟪a, T b⟫_ℂ)
    (x y : H ⊗[ℂ] K) : ⟪S.rTensor K x, y⟫_ℂ = ⟪x, T.rTensor K y⟫_ℂ := by
  induction x with
  | tmul a k =>
    induction y with
    | tmul b k' => simp only [ContinuousLinearMap.rTensor_tmul, TensorProduct.inner_tmul, h]
    | add y y' hy hy' => simp only [map_add, inner_add_right, hy, hy']
  | add x x' hx hx' => simp only [map_add, inner_add_left, hx, hx']

theorem inner_lTensor (S T : K →L[ℂ] K) (h : ∀ a b, ⟪S a, b⟫_ℂ = ⟪a, T b⟫_ℂ)
    (x y : H ⊗[ℂ] K) : ⟪S.lTensor H x, y⟫_ℂ = ⟪x, T.lTensor H y⟫_ℂ := by
  induction x with
  | tmul a k =>
    induction y with
    | tmul b k' => simp only [ContinuousLinearMap.lTensor_tmul, TensorProduct.inner_tmul, h]
    | add y y' hy hy' => simp only [map_add, inner_add_right, hy, hy']
  | add x x' hx hx' => simp only [map_add, inner_add_left, hx, hx']

theorem rTensor_mul_lTensor (S : H →L[ℂ] H) (T : K →L[ℂ] K) :
    S.rTensor K * T.lTensor H = T.lTensor H * S.rTensor K := by
  ext x
  induction x with
  | tmul a k => rfl
  | add x x' hx hx' => simp only [map_add, hx, hx']

end Tensor

section Copies

variable {ℬ : Type u} {𝒟 : Type v} [CStarAlgebra ℬ] [CStarAlgebra 𝒟] [PartialOrder ℬ]
  [StarOrderedRing ℬ] [PartialOrder 𝒟] [StarOrderedRing 𝒟]

def TensH (f : ℬ →ₚ[ℂ] ℂ) (g : 𝒟 →ₚ[ℂ] ℂ) : Type (max u v) :=
  Completion (f.GNS ⊗[ℂ] g.GNS)

noncomputable instance (f : ℬ →ₚ[ℂ] ℂ) (g : 𝒟 →ₚ[ℂ] ℂ) : NormedAddCommGroup (TensH f g) :=
  inferInstanceAs (NormedAddCommGroup (Completion (f.GNS ⊗[ℂ] g.GNS)))

noncomputable instance (f : ℬ →ₚ[ℂ] ℂ) (g : 𝒟 →ₚ[ℂ] ℂ) : InnerProductSpace ℂ (TensH f g) :=
  inferInstanceAs (InnerProductSpace ℂ (Completion (f.GNS ⊗[ℂ] g.GNS)))

instance (f : ℬ →ₚ[ℂ] ℂ) (g : 𝒟 →ₚ[ℂ] ℂ) : CompleteSpace (TensH f g) :=
  inferInstanceAs (CompleteSpace (Completion (f.GNS ⊗[ℂ] g.GNS)))

variable (f : ℬ →ₚ[ℂ] ℂ) (g : 𝒟 →ₚ[ℂ] ℂ)

noncomputable def TensH.mk (x : f.GNS ⊗[ℂ] g.GNS) : TensH f g :=
  (x : Completion (f.GNS ⊗[ℂ] g.GNS))

noncomputable def TensH.lift (T : (f.GNS ⊗[ℂ] g.GNS) →L[ℂ] (f.GNS ⊗[ℂ] g.GNS)) :
    TensH f g →L[ℂ] TensH f g :=
  T.completion

variable {f g}

theorem TensH.lift_mk (T : (f.GNS ⊗[ℂ] g.GNS) →L[ℂ] (f.GNS ⊗[ℂ] g.GNS))
    (x : f.GNS ⊗[ℂ] g.GNS) : TensH.lift f g T (TensH.mk f g x) = TensH.mk f g (T x) :=
  ContinuousLinearMap.completion_apply_coe T x

theorem TensH.norm_mk (x : f.GNS ⊗[ℂ] g.GNS) : ‖TensH.mk f g x‖ = ‖x‖ :=
  Completion.norm_coe x

theorem TensH.inner_mk (x y : f.GNS ⊗[ℂ] g.GNS) :
    ⟪TensH.mk f g x, TensH.mk f g y⟫_ℂ = ⟪x, y⟫_ℂ :=
  Completion.inner_coe x y

theorem TensH.denseRange_mk : DenseRange (TensH.mk f g) :=
  Completion.denseRange_coe

theorem TensH.continuous_mk : Continuous (TensH.mk f g) :=
  Completion.continuous_coe _

noncomputable def gnsVec (f : ℬ →ₚ[ℂ] ℂ) (b : ℬ) : f.GNS := (f.toPreGNS b : f.GNS)

theorem gns_apply_gnsVec (b c : ℬ) : f.gnsStarAlgHom b (gnsVec f c) = gnsVec f (b * c) := by
  simp [gnsVec, PositiveLinearMap.gnsStarAlgHom_apply]

theorem norm_gnsVec_sq (b : ℬ) : (‖gnsVec f b‖ : ℂ) ^ 2 = f (star b * b) := by
  rw [gnsVec, Completion.norm_coe, PositiveLinearMap.preGNS_norm_sq]
  rfl

theorem inner_gnsVec (b c : ℬ) : ⟪gnsVec f b, gnsVec f c⟫_ℂ = f (star b * c) := by
  rw [gnsVec, gnsVec, Completion.inner_coe, PositiveLinearMap.preGNS_inner_def]
  rfl

theorem norm_gnsVec_one (hf : f 1 = 1) : ‖gnsVec f 1‖ = 1 := by
  have h := norm_gnsVec_sq (f := f) 1
  rw [star_one, one_mul, hf] at h
  have h2 : ‖gnsVec f 1‖ ^ 2 = 1 := by exact_mod_cast h
  have h3 := norm_nonneg (gnsVec f 1)
  nlinarith [sq_nonneg (‖gnsVec f 1‖ - 1), sq_nonneg (‖gnsVec f 1‖ + 1)]

theorem denseRange_gnsVec : DenseRange (gnsVec f) := by
  have h : gnsVec f = ((↑) : f.PreGNS → f.GNS) ∘ f.toPreGNS := rfl
  rw [h]
  exact Completion.denseRange_coe.comp f.toPreGNS.surjective.denseRange
    (Completion.continuous_coe _)

theorem gns_inner_adjoint (b : ℬ) (x y : f.GNS) :
    ⟪f.gnsStarAlgHom (star b) x, y⟫_ℂ = ⟪x, f.gnsStarAlgHom b y⟫_ℂ := by
  rw [map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

variable (f g)

noncomputable def leftCopy : ℬ →⋆ₐ[ℂ] (TensH f g →L[ℂ] TensH f g) where
  toFun b := TensH.lift f g ((f.gnsStarAlgHom b).rTensor g.GNS)
  map_one' := by
    simp only [map_one, ContinuousLinearMap.rTensor_one]
    exact completion_one
  map_mul' a b := by
    simp only [map_mul, ContinuousLinearMap.rTensor_mul]
    exact completion_mul _ _
  map_zero' := by
    simp only [map_zero, ContinuousLinearMap.rTensor_zero]
    exact completion_zero
  map_add' a b := by
    simp only [map_add, ContinuousLinearMap.rTensor_add]
    exact completion_add _ _
  commutes' r := by
    simp only [Algebra.algebraMap_eq_smul_one, map_smul, map_one, ContinuousLinearMap.rTensor_smul,
      ContinuousLinearMap.rTensor_one]
    rw [TensH.lift, completion_smul, completion_one]
    rfl
  map_star' b := by
    show TensH.lift f g ((f.gnsStarAlgHom (star b)).rTensor g.GNS) =
      star (TensH.lift f g ((f.gnsStarAlgHom b).rTensor g.GNS))
    exact (star_completion _ _ (inner_rTensor _ _ (gns_inner_adjoint b))).symm

noncomputable def rightCopy : 𝒟 →⋆ₐ[ℂ] (TensH f g →L[ℂ] TensH f g) where
  toFun d := TensH.lift f g ((g.gnsStarAlgHom d).lTensor f.GNS)
  map_one' := by
    simp only [map_one, ContinuousLinearMap.lTensor_one]
    exact completion_one
  map_mul' a b := by
    simp only [map_mul, ContinuousLinearMap.lTensor_mul]
    exact completion_mul _ _
  map_zero' := by
    simp only [map_zero, ContinuousLinearMap.lTensor_zero]
    exact completion_zero
  map_add' a b := by
    simp only [map_add, ContinuousLinearMap.lTensor_add]
    exact completion_add _ _
  commutes' r := by
    simp only [Algebra.algebraMap_eq_smul_one, map_smul, map_one, ContinuousLinearMap.lTensor_smul,
      ContinuousLinearMap.lTensor_one]
    rw [TensH.lift, completion_smul, completion_one]
    rfl
  map_star' d := by
    show TensH.lift f g ((g.gnsStarAlgHom (star d)).lTensor f.GNS) =
      star (TensH.lift f g ((g.gnsStarAlgHom d).lTensor f.GNS))
    exact (star_completion _ _ (inner_lTensor _ _ (gns_inner_adjoint d))).symm

noncomputable def cyclicVec : TensH f g := TensH.mk f g (gnsVec f 1 ⊗ₜ[ℂ] gnsVec g 1)

variable {f g}

theorem leftCopy_apply_mk (b : ℬ) (h : f.GNS) (k : g.GNS) :
    leftCopy f g b (TensH.mk f g (h ⊗ₜ[ℂ] k)) = TensH.mk f g (f.gnsStarAlgHom b h ⊗ₜ[ℂ] k) :=
  TensH.lift_mk _ _

theorem rightCopy_apply_mk (d : 𝒟) (h : f.GNS) (k : g.GNS) :
    rightCopy f g d (TensH.mk f g (h ⊗ₜ[ℂ] k)) = TensH.mk f g (h ⊗ₜ[ℂ] g.gnsStarAlgHom d k) :=
  TensH.lift_mk _ _

theorem leftCopy_commute (b : ℬ) (d : 𝒟) : Commute (leftCopy f g b) (rightCopy f g d) := by
  have h := completion_mul ((f.gnsStarAlgHom b).rTensor g.GNS) ((g.gnsStarAlgHom d).lTensor f.GNS)
  have h' := completion_mul ((g.gnsStarAlgHom d).lTensor f.GNS) ((f.gnsStarAlgHom b).rTensor g.GNS)
  rw [rTensor_mul_lTensor] at h
  exact h.symm.trans h'

theorem copies_cyclicVec (b : ℬ) (d : 𝒟) :
    leftCopy f g b (rightCopy f g d (cyclicVec f g)) =
      TensH.mk f g (gnsVec f b ⊗ₜ[ℂ] gnsVec g d) := by
  rw [cyclicVec, rightCopy_apply_mk, leftCopy_apply_mk, gns_apply_gnsVec, gns_apply_gnsVec, mul_one,
    mul_one]

theorem norm_cyclicVec (hf : f 1 = 1) (hg : g 1 = 1) : ‖cyclicVec f g‖ = 1 := by
  rw [cyclicVec, TensH.norm_mk, TensorProduct.norm_tmul, norm_gnsVec_one hf, norm_gnsVec_one hg,
    mul_one]

theorem rightCopy_ne_zero (hf : f 1 = 1) (d : 𝒟) (hd : g (star d * d) ≠ 0) :
    rightCopy f g d ≠ 0 := by
  intro h
  have h1 := congrArg (fun T => ‖leftCopy f g 1 (T (cyclicVec f g))‖) h
  simp only [zero_apply, map_zero, norm_zero] at h1
  rw [copies_cyclicVec, TensH.norm_mk, TensorProduct.norm_tmul, norm_gnsVec_one hf, one_mul]
    at h1
  apply hd
  rw [← norm_gnsVec_sq, h1]
  simp

end Copies

end B0060
