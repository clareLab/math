module

public import B0189.Spectrum.PowerProduct

@[expose] public section

noncomputable section

namespace B0189

open Statements Matrix
open scoped ComplexOrder Kronecker

variable {G H K : Graph}

theorem classical_trans (h : ClassicalCohomomorphism G H) (h' : ClassicalCohomomorphism H K) :
    ClassicalCohomomorphism G K := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨g, hg⟩ := h'
  exact ⟨g ∘ f, fun i j hij => hg _ _ (hf i j hij)⟩

theorem quantum_trans (h : QuantumCohomomorphism G H) (h' : QuantumCohomomorphism H K) :
    QuantumCohomomorphism G K := by
  obtain ⟨d, hd, P, ⟨hs, hp, ho⟩, hP⟩ := h
  obtain ⟨r, hr, Q, ⟨ht, hq, hu⟩, hQ⟩ := h'
  let A := fun i z => ∑ y, P i y ⊗ₖ Q y z
  have ha (i) : ∑ z, A i z = 1 := by
    unfold A
    rw [Finset.sum_comm]
    simp only [← kronecker_sum_right, ht, ← kronecker_sum_left, hs, one_kronecker_one]
  have hb (i z w) : A i z * A i w = if z = w then A i z else 0 := by
    unfold A
    rw [Finset.sum_mul_sum]
    have he (y) : ∑ x, (P i y ⊗ₖ Q y z) * (P i x ⊗ₖ Q x w) =
        if z = w then P i y ⊗ₖ Q y z else 0 := by
      rw [Finset.sum_eq_single y]
      · rw [← mul_kronecker_mul, hp, hq, ite_eq_left rfl]
        split <;> simp
      · intro x _ hxy
        rw [← mul_kronecker_mul, hp, ite_eq_right hxy.symm, zero_kronecker]
      · simp
    simp only [he]
    split <;> simp
  have hc (i j z w) (hij : ¬ G.rel i j) (hzw : K.rel z w) : A i z * A j w = 0 := by
    unfold A
    rw [Finset.sum_mul_sum]
    refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun x _ => ?_
    rw [← mul_kronecker_mul]
    by_cases hyx : H.rel y x
    · rw [ho i j y x hij hyx, zero_kronecker]
    · rw [hu y x z w hyx hzw, kronecker_zero]
  have he (i z) : IsSelfAdjoint (A i z) := by
    unfold IsSelfAdjoint A
    rw [star_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [star_eq_conjTranspose, conjTranspose_kronecker, show (P i y)ᴴ = P i y from hP i y,
      show (Q y z)ᴴ = Q y z from hQ y z]
  let e : Fin (d * r) ≃ Fin d × Fin r := finProdFinEquiv.symm
  refine ⟨d * r, Nat.mul_pos hd hr, fun i z => (A i z).submatrix e e,
    ⟨fun i => ?_, fun i z w => ?_, fun i j z w hij hzw => ?_⟩, fun i z => ?_⟩
  · rw [← submatrix_one_equiv e, ← ha i]
    ext a b
    simp only [Matrix.sum_apply, submatrix_apply]
  · rw [submatrix_mul_equiv, hb]
    split <;> rfl
  · rw [submatrix_mul_equiv, hc _ _ _ _ hij hzw]
    rfl
  · change (A i z)ᴴ.submatrix e e = _
    rw [show (A i z)ᴴ = A i z from he i z]

end B0189

end
