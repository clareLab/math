module

public import B0077.Spectral.Entropy
public import B0077.Spectral.Interpolation
public import B0077.States.Reduced

@[expose] public section

namespace B0077

open Matrix
open scoped ComplexOrder

section Spectral

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

theorem vonNeumannEntropy_eq {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    vonNeumannEntropy X = ∑ k, Real.negMulLog (hX.eigenvalues k) / Real.log 2 := by
  rw [vonNeumannEntropy, dite_eq_left_of_eq_true (eq_true hX)]

theorem vonNeumannEntropy_submatrix (e : m ≃ n) {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    vonNeumannEntropy (X.submatrix e e) = vonNeumannEntropy X := by
  rw [vonNeumannEntropy_eq hX, vonNeumannEntropy_eq (hX.submatrix e)]
  exact sum_eigenvalues_submatrix e hX (hX.submatrix e) (fun x => Real.negMulLog x / Real.log 2)

theorem sum_eigenvalues_transpose {X : Matrix n n ℂ} (hX : X.IsHermitian) (f : ℝ → ℝ) :
    ∑ k, f (hX.transpose.eigenvalues k) = ∑ k, f (hX.eigenvalues k) := by
  rw [sum_eigenvalues_eq_re_trace, sum_eigenvalues_eq_re_trace, cfc_transpose, trace_transpose]

theorem vonNeumannEntropy_mul_conjTranspose_comm (M : Matrix n m ℂ) :
    vonNeumannEntropy (M * Mᴴ) = vonNeumannEntropy (Mᴴ * M) := by
  rw [vonNeumannEntropy_eq (isHermitian_mul_conjTranspose_self M),
    vonNeumannEntropy_eq (isHermitian_conjTranspose_mul_self M)]
  exact sum_eigenvalues_mul_conjTranspose M _ _ (f := fun x => Real.negMulLog x / Real.log 2)
    (by simp)

theorem vonNeumannEntropy_transpose {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    vonNeumannEntropy Xᵀ = vonNeumannEntropy X := by
  rw [vonNeumannEntropy_eq hX, vonNeumannEntropy_eq hX.transpose]
  exact sum_eigenvalues_transpose hX (fun x => Real.negMulLog x / Real.log 2)

theorem vonNeumannEntropy_nonneg {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    0 ≤ vonNeumannEntropy ρ := by
  rw [vonNeumannEntropy_eq hρ.isHermitian, ← Finset.sum_div]
  apply div_nonneg _ (Real.log_nonneg one_le_two)
  have hsum : ∑ k, hρ.1.eigenvalues k = 1 := by
    have h := congrArg RCLike.re hρ.isHermitian.trace_eq_sum_eigenvalues
    rw [htr] at h
    simp only [RCLike.one_re, map_sum, RCLike.ofReal_re] at h
    exact h.symm
  refine Finset.sum_nonneg fun k _ => Real.negMulLog_nonneg (hρ.eigenvalues_nonneg k) ?_
  rw [← hsum]
  exact Finset.single_le_sum (fun j _ => hρ.eigenvalues_nonneg j) (Finset.mem_univ k)

end Spectral

section Sites

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → ℕ}

def subtypeConfigEquiv {p q : ι → Prop} (h : ∀ i, p i ↔ q i) :
    (∀ i : {i // p i}, Fin (D i)) ≃ (∀ i : {i // q i}, Fin (D i)) where
  toFun y i := y ⟨i.1, (h i.1).mpr i.2⟩
  invFun z i := z ⟨i.1, (h i.1).mp i.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem matricization_compl (ψ : (∀ i, Fin (D i)) → ℂ) (A : Finset ι) :
    matricization ψ Aᶜ = (matricization ψ A).transpose.submatrix
      (subtypeConfigEquiv (D := D) (fun i => Finset.mem_compl))
      (subtypeConfigEquiv (D := D) (fun i => by simp)) := by
  ext y z
  simp only [matricization, transpose_apply, submatrix_apply]
  congr 1
  funext i
  by_cases hi : i ∈ A
  · have hi' : i ∉ Aᶜ := by simpa using hi
    simp [Equiv.piEquivPiSubtypeProd_symm_apply, hi, hi', subtypeConfigEquiv]
  · have hi' : i ∈ Aᶜ := by simpa using hi
    simp [Equiv.piEquivPiSubtypeProd_symm_apply, hi, hi', subtypeConfigEquiv]

theorem vonNeumannEntropy_reducedState_compl (ψ : (∀ i, Fin (D i)) → ℂ) (A : Finset ι) :
    vonNeumannEntropy (reducedState ψ Aᶜ) = vonNeumannEntropy (reducedState ψ A) := by
  rw [reducedState_eq_mul_conjTranspose, reducedState_eq_mul_conjTranspose, matricization_compl,
    conjTranspose_submatrix, submatrix_mul_equiv,
    vonNeumannEntropy_submatrix _ (isHermitian_mul_conjTranspose_self _),
    vonNeumannEntropy_mul_conjTranspose_comm (matricization ψ A).transpose]
  have h : ((matricization ψ A).transpose)ᴴ * (matricization ψ A).transpose =
      (matricization ψ A * (matricization ψ A)ᴴ).transpose := by
    rw [transpose_mul, conjTranspose_transpose_eq_transpose_conjTranspose]
  rw [h, vonNeumannEntropy_transpose (isHermitian_mul_conjTranspose_self _)]

theorem vonNeumannEntropy_reducedState_eq_zero_of_card (ψ : (∀ i, Fin (D i)) → ℂ)
    (hψ : star ψ ⬝ᵥ ψ = 1) (A : Finset ι)
    (hA : Fintype.card (∀ i : {i // i ∉ A}, Fin (D i)) = 1) :
    vonNeumannEntropy (reducedState ψ A) = 0 := by
  refine le_antisymm ?_ (vonNeumannEntropy_nonneg (posSemidef_reducedState ψ A)
    ((trace_reducedState ψ A).trans hψ))
  have h := vonNeumannEntropy_le_logb_rank (posSemidef_reducedState ψ A)
    ((trace_reducedState ψ A).trans hψ) (R := 1) (by
      rw [reducedState_eq_mul_conjTranspose, rank_self_mul_conjTranspose, ← hA]
      exact rank_le_card_width _)
  simpa using h

theorem vonNeumannEntropy_reducedState_univ (ψ : (∀ i, Fin (D i)) → ℂ)
    (hψ : star ψ ⬝ᵥ ψ = 1) : vonNeumannEntropy (reducedState ψ Finset.univ) = 0 := by
  apply vonNeumannEntropy_reducedState_eq_zero_of_card ψ hψ
  rw [Fintype.card_eq_one_iff]
  refine ⟨fun i => absurd (Finset.mem_univ i.1) i.2, fun y => ?_⟩
  funext i
  exact absurd (Finset.mem_univ i.1) i.2

theorem vonNeumannEntropy_reducedState_empty (ψ : (∀ i, Fin (D i)) → ℂ)
    (hψ : star ψ ⬝ᵥ ψ = 1) : vonNeumannEntropy (reducedState ψ ∅) = 0 := by
  rw [← Finset.compl_univ, vonNeumannEntropy_reducedState_compl,
    vonNeumannEntropy_reducedState_univ ψ hψ]

end Sites

end B0077
