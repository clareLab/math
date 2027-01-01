module

public import B0208.Witness.LeadingConstant

@[expose] public section

namespace B0208

open Finset Matrix Equiv B0077

variable {N : ℕ}

def controlSplitEquiv (k N : ℕ) : (Fin (k + N) → Fin 2) ≃ (Fin N → Fin 2) × (Fin k → Fin 2) :=
  ((Equiv.arrowCongr finSumFinEquiv (Equiv.refl (Fin 2))).symm.trans
    (Equiv.sumArrowEquivProdArrow (Fin k) (Fin N) (Fin 2))).trans (Equiv.prodComm _ _)

noncomputable def controlledUnitary (k : ℕ) (U : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) :
    Matrix (Fin (k + N) → Fin 2) (Fin (k + N) → Fin 2) ℂ :=
  (blockDiagonal fun f : Fin k → Fin 2 => if f = 0 then U else 1).submatrix
    (controlSplitEquiv k N) (controlSplitEquiv k N)

theorem controlledUnitary_mem_unitaryGroup (k : ℕ) {U : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ}
    (hU : U ∈ unitaryGroup _ ℂ) : controlledUnitary k U ∈ unitaryGroup _ ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, controlledUnitary, conjTranspose_submatrix,
    submatrix_mul_equiv, blockDiagonal_conjTranspose, ← blockDiagonal_mul]
  have h : (fun f : Fin k → Fin 2 => (if f = 0 then U else 1)ᴴ * (if f = 0 then U else 1)) =
      1 := by
    funext f
    split_ifs
    · rw [Pi.one_apply]
      simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
    · simp
  rw [h, blockDiagonal_one, submatrix_one_equiv]

theorem controlledUnitary_apply_zero (k : ℕ) (U : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ)
    (y x : Fin N → Fin 2) :
    controlledUnitary k U ((controlSplitEquiv k N).symm (y, 0))
        ((controlSplitEquiv k N).symm (x, 0)) =
      U y x := by
  simp [controlledUnitary, blockDiagonal_apply]

end B0208
