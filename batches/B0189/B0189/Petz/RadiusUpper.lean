module

public import B0189.Petz.RadiusBasic

@[expose] public section

noncomputable section

namespace B0189

open Statements Matrix
open scoped ComplexOrder Kronecker

section Blocks

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] in
theorem sum_fromBlocks_left {κ : Type} [Fintype κ] (F : κ → Matrix α α ℂ) :
    ∑ k, fromBlocks (F k) 0 0 (0 : Matrix β β ℂ) = fromBlocks (∑ k, F k) 0 0 0 := by
  ext (a | a) (b | b) <;> simp [Matrix.sum_apply]

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] in
theorem sum_fromBlocks_right {κ : Type} [Fintype κ] (F : κ → Matrix β β ℂ) :
    ∑ k, fromBlocks (0 : Matrix α α ℂ) 0 0 (F k) = fromBlocks 0 0 0 (∑ k, F k) := by
  ext (a | a) (b | b) <;> simp [Matrix.sum_apply]

theorem resolution_fromBlocks {A : Matrix α α ℂ} {D : Matrix β β ℂ} (hA : A.IsHermitian)
    (hD : D.IsHermitian) :
    ∃ R : α ⊕ β → Matrix (α ⊕ β) (α ⊕ β) ℂ,
      (∀ x y, R x * R y = if x = y then R x else 0) ∧ ∑ x, R x = 1 ∧
      (∀ x, IsSelfAdjoint (R x)) ∧ ∀ f g : ℝ → ℝ,
        fromBlocks (cfc f A) 0 0 (cfc g D) =
          ∑ x, Sum.elim (fun i => f (hA.eigenvalues i)) (fun j => g (hD.eigenvalues j)) x •
            R x := by
  refine ⟨Sum.elim (fun i => fromBlocks (eigenvectorProjection hA i) 0 0 0)
    (fun j => fromBlocks 0 0 0 (eigenvectorProjection hD j)), ?_, ?_, ?_, ?_⟩
  · rintro (i | j) (i' | j')
    · simp only [Sum.elim_inl, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero,
        eigenvectorProjection_mul, Sum.inl.injEq]
      split_ifs <;> simp
    · simp [fromBlocks_multiply]
    · simp [fromBlocks_multiply]
    · simp only [Sum.elim_inr, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero,
        zero_add, eigenvectorProjection_mul, Sum.inr.injEq]
      split_ifs <;> simp
  · rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [sum_fromBlocks_left, sum_fromBlocks_right, sum_eigenvectorProjection,
      sum_eigenvectorProjection, fromBlocks_add]
    simp [fromBlocks_one]
  · rintro (i | j)
    · show (fromBlocks (eigenvectorProjection hA i) 0 0 (0 : Matrix β β ℂ))ᴴ = _
      rw [fromBlocks_conjTranspose, show (eigenvectorProjection hA i)ᴴ = _ from
        isSelfAdjoint_eigenvectorProjection hA i]
      simp
    · show (fromBlocks (0 : Matrix α α ℂ) 0 0 (eigenvectorProjection hD j))ᴴ = _
      rw [fromBlocks_conjTranspose, show (eigenvectorProjection hD j)ᴴ = _ from
        isSelfAdjoint_eigenvectorProjection hD j]
      simp
  · intro f g
    rw [cfc_eq_sum_eigenvectorProjection hA, cfc_eq_sum_eigenvectorProjection hD,
      Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    simp only [fromBlocks_smul, smul_zero]
    rw [sum_fromBlocks_left, sum_fromBlocks_right, fromBlocks_add]
    simp

theorem cfc_fromBlocks {A : Matrix α α ℂ} {D : Matrix β β ℂ} (hA : A.IsHermitian)
    (hD : D.IsHermitian) (f : ℝ → ℝ) :
    cfc f (fromBlocks A 0 0 D) = fromBlocks (cfc f A) 0 0 (cfc f D) := by
  obtain ⟨R, hR, hRs, hRh, hRf⟩ := resolution_fromBlocks hA hD
  have h := hRf (fun x => x) (fun x => x)
  rw [cfc_id' ℝ A (show IsSelfAdjoint A from hA), cfc_id' ℝ D (show IsSelfAdjoint D from hD)] at h
  rw [h, cfc_sum_smul_of_resolution R _ hR hRs (isSelfAdjoint_sum_smul hRh _), hRf f f]
  refine Finset.sum_congr rfl fun x _ => ?_
  rcases x with i | j <;> rfl

theorem posDef_fromBlocks {A : Matrix α α ℂ} {D : Matrix β β ℂ} (hA : A.PosDef)
    (hD : D.PosDef) : (fromBlocks A 0 0 D).PosDef := by
  obtain ⟨R, hR, hRs, hRh, hRf⟩ := resolution_fromBlocks hA.1 hD.1
  have h := hRf (fun x => x) (fun x => x)
  rw [cfc_id' ℝ A (show IsSelfAdjoint A from hA.1),
    cfc_id' ℝ D (show IsSelfAdjoint D from hD.1)] at h
  rw [h]
  exact posDef_sum_smul_of_resolution R _ hR hRs hRh fun x => by
    rcases x with i | j
    · exact hA.eigenvalues_pos i
    · exact hD.eigenvalues_pos j

theorem posSemidef_fromBlocks {A : Matrix α α ℂ} {D : Matrix β β ℂ} (hA : A.PosSemidef)
    (hD : D.PosSemidef) : (fromBlocks A 0 0 D).PosSemidef := by
  obtain ⟨R, hR, hRs, hRh, hRf⟩ := resolution_fromBlocks hA.1 hD.1
  have h := hRf (fun x => x) (fun x => x)
  rw [cfc_id' ℝ A (show IsSelfAdjoint A from hA.1),
    cfc_id' ℝ D (show IsSelfAdjoint D from hD.1)] at h
  rw [h]
  exact posSemidef_sum_smul (fun x => posSemidef_of_isSelfAdjoint_of_idempotent (hRh x)
    (by rw [hR, ite_eq_left rfl])) fun x => by
    rcases x with i | j
    · exact hA.eigenvalues_nonneg i
    · exact hD.eigenvalues_nonneg j

theorem cfc_rpow_zero_matrix {q : ℝ} (hq : 0 < q) :
    cfc (fun r : ℝ => r ^ q) (0 : Matrix α α ℂ) = 0 := by
  rw [cfc_apply_zero, Real.zero_rpow hq.ne', map_zero]

end Blocks

section KroneckerPower

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

theorem cfc_rpow_kronecker {A : Matrix α α ℂ} {B : Matrix β β ℂ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) (q : ℝ) :
    cfc (fun r : ℝ => r ^ q) (A ⊗ₖ B) =
      cfc (fun r : ℝ => r ^ q) A ⊗ₖ cfc (fun r : ℝ => r ^ q) B := by
  set R : α × β → Matrix (α × β) (α × β) ℂ :=
    fun x => eigenvectorProjection hA.1 x.1 ⊗ₖ eigenvectorProjection hB.1 x.2 with hRdef
  have hR : ∀ x y, R x * R y = if x = y then R x else 0 := by
    rintro ⟨i, j⟩ ⟨i', j'⟩
    simp only [hRdef, ← mul_kronecker_mul, eigenvectorProjection_mul, Prod.mk.injEq]
    by_cases hi : i = i' <;> by_cases hj : j = j' <;> simp [hi, hj]
  have hRs : ∑ x, R x = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [hRdef, ← kronecker_sum_right, sum_eigenvectorProjection, ← kronecker_sum_left,
      one_kronecker_one]
  have hRh : ∀ x, IsSelfAdjoint (R x) := fun x => by
    show (eigenvectorProjection hA.1 x.1 ⊗ₖ eigenvectorProjection hB.1 x.2)ᴴ = _
    rw [conjTranspose_kronecker,
      show (eigenvectorProjection hA.1 x.1)ᴴ = _ from isSelfAdjoint_eigenvectorProjection hA.1 _,
      show (eigenvectorProjection hB.1 x.2)ᴴ = _ from isSelfAdjoint_eigenvectorProjection hB.1 _]
  have hexp : ∀ f : ℝ → ℝ, cfc f A ⊗ₖ cfc f B =
      ∑ x, (f (hA.1.eigenvalues x.1) * f (hB.1.eigenvalues x.2)) • R x := fun f => by
    rw [cfc_eq_sum_eigenvectorProjection hA.1, cfc_eq_sum_eigenvectorProjection hB.1,
      kronecker_sum_left, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [kronecker_sum_right]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_kronecker, kronecker_smul, smul_smul]
  have h := hexp (fun x => x)
  rw [cfc_id' ℝ A (show IsSelfAdjoint A from hA.1),
    cfc_id' ℝ B (show IsSelfAdjoint B from hB.1)] at h
  rw [h, cfc_sum_smul_of_resolution R _ hR hRs (isSelfAdjoint_sum_smul hRh _), hexp]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Real.mul_rpow (hA.eigenvalues_nonneg x.1) (hB.eigenvalues_nonneg x.2)]

omit [DecidableEq α] [DecidableEq β] in
theorem re_trace_kronecker_of_isSelfAdjoint {A : Matrix α α ℂ} {B : Matrix β β ℂ}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    (A ⊗ₖ B).trace.re = A.trace.re * B.trace.re := by
  rw [trace_kronecker, trace_eq_re_of_isSelfAdjoint hA, trace_eq_re_of_isSelfAdjoint hB,
    ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_re]

end KroneckerPower

end B0189

end
