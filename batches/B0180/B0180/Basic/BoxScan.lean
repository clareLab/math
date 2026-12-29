module

public import B0180.Basic.NormLex
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

open B0041

namespace B0180

open Finset

variable {d : ℕ}

def boxVec (R idx : ℕ) : Fin d → ℤ :=
  fun t => ((idx / (2 * R + 1) ^ t.1 % (2 * R + 1) : ℕ) : ℤ) - R

theorem boxVec_mem (R idx : ℕ) : boxVec (d := d) R idx ∈ box R := by
  rw [mem_box, nrm_le_iff]
  intro t
  have h := Nat.mod_lt (idx / (2 * R + 1) ^ t.1) (show 0 < 2 * R + 1 by omega)
  unfold boxVec
  omega

theorem exists_boxVec {R : ℕ} {w : Fin d → ℤ} (hw : w ∈ box R) :
    ∃ idx < (2 * R + 1) ^ d, boxVec R idx = w := by
  rw [mem_box, nrm_le_iff] at hw
  let f : Fin d → Fin (2 * R + 1) := fun t => ⟨(w t + R).toNat, by have := hw t; omega⟩
  refine ⟨finFunctionFinEquiv f, (finFunctionFinEquiv f).2, funext fun t => ?_⟩
  have e : ((finFunctionFinEquiv.symm (finFunctionFinEquiv f) t : Fin (2 * R + 1)) : ℕ) =
      (finFunctionFinEquiv f : ℕ) / (2 * R + 1) ^ t.1 % (2 * R + 1) := rfl
  rw [Equiv.symm_apply_apply] at e
  unfold boxVec
  rw [← e]
  have := hw t
  show (((w t + R).toNat : ℕ) : ℤ) - R = w t
  omega

theorem minNormLex_eq_of_least {P : (Fin d → ℤ) → Prop} {R : ℕ} {b : Fin d → ℤ}
    (hb : b ∈ box R) (hP : P b)
    (hmin : ∀ u ∈ box R, P u → nrm b < nrm u ∨ (nrm b = nrm u ∧ toLex b ≤ toLex u)) :
    minNormLex P = b := by
  have hs := minNormLex_spec ⟨b, hP⟩
  have h1 : nrm (minNormLex P) ≤ nrm b := hs.2.1 b hP
  have hmem : minNormLex P ∈ box R := mem_box.2 (h1.trans (mem_box.1 hb))
  rcases hmin _ hmem hs.1 with h | ⟨h, h'⟩
  · omega
  · have h2 := hs.2.2 b hP (le_of_eq h)
    exact toLex.injective (le_antisymm h2 h')

end B0180
