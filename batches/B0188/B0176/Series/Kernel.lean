module

public import B0176.Coherence.RingEquiv
public import B0176.Series.Equivalences
public import B0176.Series.Generation
public import Mathlib.LinearAlgebra.FreeModule.PID

@[expose] public section

noncomputable section

namespace B0176

open Matrix

universe u v w

namespace Series

variable {B : Type u} {X : Type w}

section CommRing

variable [CommRing B]

def constantKernel {a b : ℕ} (A : Matrix (Fin a) (Fin b) (Series B X)) :
    Submodule B (Fin b → B) where
  carrier := {e | ∃ y : Fin b → Series B X, A *ᵥ y = 0 ∧ coeffVec y [] = e}
  zero_mem' := ⟨0, Matrix.mulVec_zero A, rfl⟩
  add_mem' := by
    rintro _ _ ⟨y, hy, rfl⟩ ⟨z, hz, rfl⟩
    exact ⟨y + z, by rw [Matrix.mulVec_add, hy, hz, add_zero], rfl⟩
  smul_mem' := by
    rintro β _ ⟨y, hy, rfl⟩
    refine ⟨fun i => y i * C β, ?_, ?_⟩
    · funext k
      have hk := congrFun hy k
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hk ⊢
      simp only [← mul_assoc, ← Finset.sum_mul, hk, zero_mul]
    · funext i
      simp only [coeffVec, coeff_mul_C, Pi.smul_apply, smul_eq_mul]
      exact mul_comm _ _

theorem mem_constantKernel {a b : ℕ} (A : Matrix (Fin a) (Fin b) (Series B X)) (e : Fin b → B) :
    e ∈ constantKernel A ↔ ∃ y : Fin b → Series B X, A *ᵥ y = 0 ∧ coeffVec y [] = e :=
  Iff.rfl

theorem mulVec_eq_sum_smul {b l : ℕ} (U : Matrix (Fin b) (Fin l) B) (d : Fin l → B) :
    U *ᵥ d = ∑ j, d j • fun i => U i j := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

variable [IsDomain B] [IsPrincipalIdealRing B]

theorem exists_kernel_basis {a b : ℕ} (A : Matrix (Fin a) (Fin b) (Series B X)) :
    ∃ (l : ℕ) (U : Matrix (Fin b) (Fin l) (Series B X)), A * U = 0 ∧
      (∀ y, A *ᵥ y = 0 → ∃ f, y = U *ᵥ f) ∧
      ∀ d : Fin l → B, coeffMatrix U [] *ᵥ d = 0 → d = 0 := by
  obtain ⟨l, e⟩ := Submodule.basisOfPid (Pi.basisFun B (Fin b)) (constantKernel A)
  have he : ∀ j, ∃ y : Fin b → Series B X, A *ᵥ y = 0 ∧ coeffVec y [] = (e j : Fin b → B) :=
    fun j => (mem_constantKernel A _).mp (e j).2
  choose y hy hyc using he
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
  refine ⟨l, U, hAU, ?_, ?_⟩
  · intro z hz
    refine exists_eq_mulVec {y | A *ᵥ y = 0} U (fun t ht => ?_) hz
    have hmem : coeffVec t [] ∈ constantKernel A := (mem_constantKernel A _).mpr ⟨t, ht, rfl⟩
    refine ⟨fun j => e.repr ⟨_, hmem⟩ j, ?_, fun x => ?_⟩
    · rw [hU0]
      have h := congrArg Subtype.val (e.sum_repr ⟨_, hmem⟩)
      rw [Submodule.coe_sum] at h
      simpa using h.symm
    · have h1 : A *ᵥ (t - U *ᵥ fun j => C (e.repr ⟨_, hmem⟩ j)) = 0 := by
        rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hAU, Matrix.zero_mulVec, ht, sub_zero]
      have h0 : coeffVec (t - U *ᵥ fun j => C (e.repr ⟨_, hmem⟩ j)) [] = 0 := by
        rw [coeffVec_sub, coeffVec_mulVec_C, hU0, sub_eq_zero]
        have h := congrArg Subtype.val (e.sum_repr ⟨_, hmem⟩)
        rw [Submodule.coe_sum] at h
        simpa using h.symm
      exact rightQuotient_eq_zero_of_mulVec x h1 h0
  · intro d hd
    rw [hU0] at hd
    have h : ∑ j, d j • e j = 0 := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      simpa using hd
    exact funext fun j => Fintype.linearIndependent_iff.mp e.linearIndependent d h j

theorem hasFreeRightKernels : HasFreeRightKernels (Series B X) := by
  intro a b A
  obtain ⟨l, U, hAU, hgen, hind⟩ := exists_kernel_basis A
  refine ⟨l, U, ⟨hAU, fun y hy => ?_⟩, fun d hd => ?_⟩
  · obtain ⟨f, hf⟩ := hgen (fun i => y i 0) (by
      funext k
      have := congrFun (congrFun hy k) 0
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this)
    refine ⟨Matrix.of fun j _ => f j, ?_⟩
    refine Matrix.ext fun i k => ?_
    rw [Subsingleton.elim k 0]
    have := congrFun hf i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
  · have h := eq_zero_of_mulVec_eq_zero U hind (f := fun j => d j 0) (by
      funext i
      have := congrFun (congrFun hd i) 0
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this)
    refine Matrix.ext fun j k => ?_
    rw [Subsingleton.elim k 0]
    exact congrFun h j

end CommRing

end Series

theorem HasFreeRightKernels.of_ringEquiv {S : Type u} {T : Type v} [Ring S] [Ring T]
    (e : S ≃+* T) (h : HasFreeRightKernels S) : HasFreeRightKernels T := by
  intro a b A
  obtain ⟨l, U, ⟨hU, hspan⟩, hind⟩ := h (A.map e.symm)
  refine ⟨l, U.map e, ⟨?_, fun y hy => ?_⟩, fun d hd => ?_⟩
  · rw [← map_symm_map e A, ← Matrix.map_mul, hU, Matrix.map_zero _ (map_zero e)]
  · obtain ⟨d, hd⟩ := hspan (y.map e.symm) (by
      rw [← Matrix.map_mul, hy, Matrix.map_zero _ (map_zero e.symm)])
    refine ⟨d.map e, ?_⟩
    rw [← Matrix.map_mul, ← hd, map_symm_map]
  · have h0 : U * d.map e.symm = 0 := by
      refine Matrix.ext fun i j => ?_
      have h1 : ((U * d.map e.symm).map e) i j = 0 := by
        rw [Matrix.map_mul, map_symm_map, hd, Matrix.zero_apply]
      simpa using h1
    rw [← map_symm_map e d, hind _ h0, Matrix.map_zero _ (map_zero e)]

namespace Series

variable {B : Type u} {X : Type v} [CommRing B] [IsDomain B] [IsPrincipalIdealRing B]

theorem hasFreeRightKernels_op : HasFreeRightKernels (Series B X)ᵐᵒᵖ :=
  HasFreeRightKernels.of_ringEquiv reverse hasFreeRightKernels

end Series

end B0176
