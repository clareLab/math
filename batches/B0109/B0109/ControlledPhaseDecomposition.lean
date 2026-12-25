module

public import B0109.LocalDecomposition
public import B0059.ControlledPhase.Local

@[expose] public section

namespace B0109

open Matrix B0059.Statements B0109.Statements
open scoped Kronecker

def reflection (j : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ := diagonal fun a => if a = j then -1 else 1

def phaseDiagonal (j : Fin 4) : Matrix Target Target ℂ := diagonal fun w => phase w j

noncomputable def controlledPhaseCoeff : Fin 8 → ℝ :=
  ![1 / 2, 1 / 2, 1 / 2, 1 / 2, -1 / 2, -1 / 2, -1 / 2, -1 / 2]

def controlledPhaseLeft : Fin 8 → Matrix (Fin 4) (Fin 4) ℂ :=
  ![1, 1, 1, 1, reflection 0, reflection 1, reflection 2, reflection 3]

def controlledPhaseRight : Fin 8 → Matrix Target Target ℂ :=
  ![phaseDiagonal 0, phaseDiagonal 1, phaseDiagonal 2, phaseDiagonal 3, phaseDiagonal 0,
    phaseDiagonal 1, phaseDiagonal 2, phaseDiagonal 3]

theorem diagonal_mem_unitaryGroup {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → ℂ)
    (hd : ∀ i, star (d i) * d i = 1) : diagonal d ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, diagonal_conjTranspose,
    diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  exact hd i

theorem reflection_mem (j : Fin 4) : reflection j ∈ Matrix.unitaryGroup (Fin 4) ℂ :=
  diagonal_mem_unitaryGroup _ fun a => by split_ifs <;> simp

theorem phaseDiagonal_mem (j : Fin 4) : phaseDiagonal j ∈ Matrix.unitaryGroup Target ℂ :=
  diagonal_mem_unitaryGroup _ fun w => B0059.star_phase_mul_self w j

theorem controlledPhase_eq_sum :
    controlledPhase =
      ∑ i, (controlledPhaseCoeff i : ℂ) • (controlledPhaseLeft i ⊗ₖ controlledPhaseRight i) := by
  ext ⟨a, w⟩ ⟨a', w'⟩
  rw [B0059.controlledPhase_apply]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, controlledPhaseCoeff, controlledPhaseLeft,
    controlledPhaseRight, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.add_apply,
    Matrix.smul_apply, kronecker_apply, reflection, phaseDiagonal, diagonal_apply, smul_eq_mul,
    Prod.mk.injEq]
  by_cases ha : a = a'
  · subst ha
    by_cases hw : w = w'
    · subst hw
      fin_cases a <;> simp <;> ring
    · simp [hw]
  · simp [ha]

theorem isLocalDecomposition_controlledPhase :
    IsLocalDecomposition controlledPhase 8 controlledPhaseCoeff controlledPhaseLeft
      controlledPhaseRight := by
  refine ⟨by norm_num, fun i => ?_, fun i => ?_, controlledPhase_eq_sum⟩
  · fin_cases i <;> simp [controlledPhaseLeft, one_mem, reflection_mem]
  · fin_cases i <;> simp [controlledPhaseRight, phaseDiagonal_mem]

theorem localDecompositionValue_bound_controlledPhase {m : ℕ} {c : Fin m → ℝ}
    {V : Fin m → Matrix (Fin 4) (Fin 4) ℂ} {W : Fin m → Matrix Target Target ℂ}
    (h : IsLocalDecomposition controlledPhase m c V W) :
    7 + 1 / 65536 ≤ localDecompositionValue c := by
  obtain ⟨N, r, G, hG, hX, hr⟩ := exists_loStar_decomposition h
  rw [← hr]
  exact B0059.controlled_phase_costs.2.2.2 N r G hG hX

theorem loStarCost_bound_controlledPhase :
    7 + 1 / 65536 ≤ loStarCost (fun X => controlledPhase * X * controlledPhaseᴴ) := by
  obtain ⟨N, r, G, hG, hX, -⟩ := exists_loStar_decomposition isLocalDecomposition_controlledPhase
  unfold loStarCost
  refine le_csInf ?_ ?_
  · exact ⟨_, N, r, G, hG, hX, rfl⟩
  rintro x ⟨M, r', G', hG', hX', rfl⟩
  exact B0059.controlled_phase_costs.2.2.2 M r' G' hG' hX'

theorem loStarCost_le_productExtent_controlledPhase :
    loStarCost (fun X => controlledPhase * X * controlledPhaseᴴ) ≤
      productExtent controlledPhase :=
  loStarCost_le_productExtent isLocalDecomposition_controlledPhase

end B0109
