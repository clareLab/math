module

public import B0144.BoundedCycles
public import B0144.CycleCertificateEight

@[expose] public noncomputable section

namespace B0144

open Statements

theorem cycleCondition_le_eight (ℓ : ℕ) [NeZero ℓ] (hℓ : ℓ ≤ 8) (A B : ZMod ℓ → ZMod ℓ → ℝ)
    (hA : IsAdjacencyMatrix A) (hB : IsAdjacencyMatrix B) :
    CycleCondition (cycleConstant ℓ) A B := by
  rcases Nat.lt_or_ge ℓ 8 with h | h
  · exact cycleCondition_le_seven ℓ (by omega) A B hA hB
  · obtain rfl : ℓ = 8 := by omega
    rw [show cycleConstant 8 = 3 / 2 from rfl]
    exact cycleCondition_eight A B hA hB

theorem boundedCycleLengths : BoundedCycleLengths := by
  intro V W _ _ _ G H _ _ σ τ L hL
  have hc := boundedCycleConstant_bounds L
  refine deltaEd_le_of_cycleBound G H σ τ _ (fun _ => (boundedCycleConstant L - 1) / 2) L hL
    (fun ℓ _ hℓ A B hA hB => ?_) (fun v v' _ _ => by linarith)
  have hℓ1 : 1 ≤ ℓ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne ℓ)
  have hk := cycleConstant_le L ℓ hℓ1 hℓ
  have hℓ8 : ℓ ≤ 8 := by have := L.isLt; omega
  exact cycleBound_of_cycleCondition hc.1 hc.2
    ((cycleCondition_le_eight ℓ hℓ8 A B hA hB).mono hk.1 hk.2)

end B0144
