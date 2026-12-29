module

public import B0176.Series.DegreewiseDomain

@[expose] public section

noncomputable section

namespace B0176.Series

open Matrix

universe u w

variable {B : Type u} [CommRing B] {X : Type w}

theorem reverseCoeff_mem {f : Series B X} (hf : f ∈ degreewiseFinite B X) :
    reverseCoeff f ∈ degreewiseFinite B X := by
  intro n
  exact ((hf n).image List.reverse).subset fun w hw =>
    ⟨w.reverse, ⟨by rw [List.length_reverse]; exact hw.1, hw.2⟩, List.reverse_reverse _⟩

def reverseFinite : degreewiseFinite B X ≃+* (degreewiseFinite B X)ᵐᵒᵖ where
  toFun f := MulOpposite.op ⟨reverseCoeff f.val, reverseCoeff_mem f.property⟩
  invFun f := ⟨reverseCoeff f.unop.val, reverseCoeff_mem f.unop.property⟩
  left_inv f := Subtype.ext (reverseCoeff_reverseCoeff f.val)
  right_inv f := MulOpposite.unop_injective (Subtype.ext (reverseCoeff_reverseCoeff f.unop.val))
  map_mul' f g := MulOpposite.unop_injective (Subtype.ext (reverseCoeff_mul f.val g.val))
  map_add' _ _ := rfl

def finiteConstantKernel {a b : ℕ} (A : Matrix (Fin a) (Fin b) (Series B X)) :
    Submodule B (Fin b → B) where
  carrier := {e | ∃ y : Fin b → Series B X, A *ᵥ y = 0 ∧ coeffVec y [] = e ∧
    ∀ i, y i ∈ degreewiseFinite B X}
  zero_mem' := ⟨0, Matrix.mulVec_zero A, rfl, fun _ => (degreewiseFinite B X).zero_mem⟩
  add_mem' := by
    rintro _ _ ⟨y, hy, rfl, hfy⟩ ⟨z, hz, rfl, hfz⟩
    exact ⟨y + z, by rw [Matrix.mulVec_add, hy, hz, add_zero], rfl,
      fun i => (degreewiseFinite B X).add_mem (hfy i) (hfz i)⟩
  smul_mem' := by
    rintro β _ ⟨y, hy, rfl, hfy⟩
    refine ⟨fun i => y i * C β, ?_, ?_,
      fun i => (degreewiseFinite B X).mul_mem (hfy i) (C_mem_degreewiseFinite β)⟩
    · funext k
      have hk := congrFun hy k
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hk ⊢
      simp only [← mul_assoc, ← Finset.sum_mul, hk, zero_mul]
    · funext i
      simp only [coeffVec, coeff_mul_C, Pi.smul_apply, smul_eq_mul]
      exact mul_comm _ _

theorem mem_finiteConstantKernel {a b : ℕ} (A : Mat (Series B X) a b) (e : Fin b → B) :
    e ∈ finiteConstantKernel A ↔ ∃ y : Fin b → Series B X, A *ᵥ y = 0 ∧ coeffVec y [] = e ∧
    ∀ i, y i ∈ degreewiseFinite B X :=
  Iff.rfl

variable [IsDomain B] [IsPrincipalIdealRing B]

theorem exists_degreewise_kernel_basis {a b : ℕ} (A : Mat (Series B X) a b) :
    ∃ (l : ℕ) (U : Mat (Series B X) b l), (∀ i j, U i j ∈ degreewiseFinite B X) ∧ A * U = 0 ∧
      (∀ y, A *ᵥ y = 0 → (∀ i, y i ∈ degreewiseFinite B X) → ∃ f, y = U *ᵥ f) ∧
      ∀ d : Fin l → B, coeffMatrix U [] *ᵥ d = 0 → d = 0 := by
  obtain ⟨l, e⟩ := Submodule.basisOfPid (Pi.basisFun B (Fin b)) (finiteConstantKernel A)
  have he : ∀ j, ∃ y : Fin b → Series B X, A *ᵥ y = 0 ∧ coeffVec y [] = (e j : Fin b → B) ∧
      ∀ i, y i ∈ degreewiseFinite B X :=
    fun j => (mem_finiteConstantKernel A _).mp (e j).2
  choose y hy hyc hyf using he
  let U : Matrix (Fin b) (Fin l) (Series B X) := Matrix.of fun i j => y j i
  have hU0 : ∀ d : Fin l → B, coeffMatrix U [] *ᵥ d = ∑ j, d j • (e j : Fin b → B) := by
    intro d
    rw [mulVec_eq_sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    exact hyc j
  have hAU : A * U = 0 := by
    refine Matrix.ext fun k j => ?_
    have := congrFun (hy j) k
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, U] using this
  have hU : ∀ i j, U i j ∈ degreewiseFinite B X := fun i j => hyf j i
  refine ⟨l, U, hU, hAU, ?_, ?_⟩
  · intro z hz hzf
    refine exists_eq_mulVec {y | A *ᵥ y = 0 ∧ ∀ i, y i ∈ degreewiseFinite B X}
      U (fun t ht => ?_) ⟨hz, hzf⟩
    have hmem : coeffVec t [] ∈ finiteConstantKernel A :=
      (mem_finiteConstantKernel A _).mpr ⟨t, ht.1, rfl, ht.2⟩
    refine ⟨fun j => e.repr ⟨_, hmem⟩ j, ?_, fun x => ?_⟩
    · rw [hU0]
      have h := congrArg Subtype.val (e.sum_repr ⟨_, hmem⟩)
      rw [Submodule.coe_sum] at h
      simpa using h.symm
    · have h1 : A *ᵥ (t - U *ᵥ fun j => C (e.repr ⟨_, hmem⟩ j)) = 0 := by
        rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hAU, Matrix.zero_mulVec, ht.1, sub_zero]
      have h0 : coeffVec (t - U *ᵥ fun j => C (e.repr ⟨_, hmem⟩ j)) [] = 0 := by
        rw [coeffVec_sub, coeffVec_mulVec_C, hU0, sub_eq_zero]
        have h := congrArg Subtype.val (e.sum_repr ⟨_, hmem⟩)
        rw [Submodule.coe_sum] at h
        simpa using h.symm
      refine ⟨rightQuotient_eq_zero_of_mulVec x h1 h0, fun i => ?_⟩
      apply rightQuotient_mem_degreewiseFinite
      apply (degreewiseFinite B X).sub_mem (ht.2 i)
      exact mulVec_mem_degreewiseFinite hU (fun j => C_mem_degreewiseFinite _) i
  · intro d hd
    rw [hU0] at hd
    have h : ∑ j, d j • e j = 0 := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      simpa using hd
    exact funext fun j => Fintype.linearIndependent_iff.mp e.linearIndependent d h j

theorem degreewise_kernel {a b : ℕ} (A : Mat (degreewiseFinite B X) a b) :
    ∃ (l : ℕ) (U : Mat (degreewiseFinite B X) b l), SpansKernel A U ∧
      ∀ d : Fin l → B, coeffMatrix (includeMatrix U) [] *ᵥ d = 0 → d = 0 := by
  obtain ⟨l, U, hU, hAU, hgen, hind⟩ := exists_degreewise_kernel_basis (includeMatrix A)
  refine ⟨l, ofDegreewiseFinite U hU, ⟨?_, fun y hy => ?_⟩, hind⟩
  · apply includeMatrix_injective
    rw [includeMatrix_mul, includeMatrix_zero, includeMatrix_ofDegreewiseFinite, hAU]
  · have hz := congrArg includeMatrix hy
    rw [includeMatrix_mul, includeMatrix_zero] at hz
    obtain ⟨f, hf⟩ := hgen (fun i => includeMatrix y i 0) (by
      funext i
      exact congrFun (congrFun hz i) 0) (fun i => (y i 0).property)
    have hfin := (detectsConstants_singleton U hind).mem_degreewiseFinite hU
      (f := f) fun i => by rw [← hf]; exact (y i 0).property
    refine ⟨Matrix.of fun j _ => ⟨f j, hfin j⟩, ?_⟩
    apply includeMatrix_injective
    rw [includeMatrix_mul, includeMatrix_ofDegreewiseFinite]
    refine Matrix.ext fun i k => ?_
    rw [Subsingleton.elim k 0]
    exact congrFun hf i

theorem hasFreeRightKernels_degreewiseFinite : HasFreeRightKernels (degreewiseFinite B X) := by
  intro a b A
  obtain ⟨l, U, hU, hind⟩ := degreewise_kernel A
  refine ⟨l, U, hU, fun d hd => ?_⟩
  have he := congrArg includeMatrix hd
  rw [includeMatrix_mul, includeMatrix_zero] at he
  have h := eq_zero_of_mulVec_eq_zero _ hind (f := fun j => includeMatrix d j 0)
    (funext fun i => congrFun (congrFun he i) 0)
  apply includeMatrix_injective
  rw [includeMatrix_zero]
  refine Matrix.ext fun i k => ?_
  rw [Subsingleton.elim k 0]
  exact congrFun h i

theorem hasFreeRightKernels_degreewiseFinite_op :
    HasFreeRightKernels (degreewiseFinite B X)ᵐᵒᵖ :=
  HasFreeRightKernels.of_ringEquiv reverseFinite hasFreeRightKernels_degreewiseFinite

end B0176.Series
