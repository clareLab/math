module

public import B0207.Kernel.Gram
public import B0207.Block.Transfer

@[expose] public section

namespace B0207

noncomputable section

open MeasureTheory Set
open scoped RealInnerProductSpace

abbrev ModelHilbert (K : ℕ) : Type := PiLp 2 fun _ : Fin (K + 1) × Fin 2 => LTwo

def modelVector (K : ℕ) (x : ℝ × ℝ × ℝ) (i : Fin 2) : ModelHilbert K :=
  WithLp.toLp 2 fun p =>
    choleskyFactor p.2 i • toLTwo (scaledTranslate (2 ^ (p.1 : ℕ)) x mollifier)

theorem inner_modelVector (K : ℕ) (x y : ℝ × ℝ × ℝ) (i l : Fin 2) :
    ⟪modelVector K x i, modelVector K y l⟫ = gramMatrix i l * scalarKernel K x y := by
  simp only [PiLp.inner_apply, modelVector, real_inner_smul_left,
    real_inner_smul_right, scalarKernel]
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← sum_choleskyFactor_mul i l, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

def kernelBound : ℝ :=
  ∑ i : Fin 2, ∑ l : Fin 2, kernelConstant i l

theorem kernelBound_nonneg : 0 ≤ kernelBound :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => kernelConstant_nonneg i l

theorem kernelConstant_le_kernelBound (i l : Fin 2) : kernelConstant i l ≤ kernelBound := by
  have h1 : kernelConstant i l ≤ ∑ l' : Fin 2, kernelConstant i l' :=
    Finset.single_le_sum (f := fun l' => kernelConstant i l')
      (fun _ _ => kernelConstant_nonneg _ _) (Finset.mem_univ l)
  have h2 : ∑ l' : Fin 2, kernelConstant i l' ≤ kernelBound :=
    Finset.single_le_sum (f := fun i' => ∑ l' : Fin 2, kernelConstant i' l')
      (fun _ _ => Finset.sum_nonneg fun _ _ => kernelConstant_nonneg _ _) (Finset.mem_univ i)
  exact h1.trans h2

theorem abs_blockVector_sub_modelVector_le (K : ℕ) (x y : ℝ × ℝ × ℝ) (i l : Fin 2) :
    |⟪blockVector K x i, blockVector K y l⟫ - ⟪modelVector K x i, modelVector K y l⟫| ≤
      kernelBound := by
  rw [inner_modelVector, mul_comm (gramMatrix i l)]
  refine (abs_vectorKernel_sub_le K x y i l).trans ?_
  have := kernelConstant_le_kernelBound i l
  have := kernelConstant_nonneg i l
  linarith

theorem exists_model_transfer (K : ℕ) (a : BlockHilbert K) :
    ∃ a' : ModelHilbert K, ‖a'‖ ≤ ‖a‖ ∧ ∀ x i,
      |⟪a, blockVector K x i⟫ - ⟪a', modelVector K x i⟫| ≤ Real.sqrt kernelBound * ‖a‖ := by
  obtain ⟨a', h1, h2⟩ := exists_transfer (fun p : (ℝ × ℝ × ℝ) × Fin 2 => blockVector K p.1 p.2)
    (fun p => modelVector K p.1 p.2) kernelBound_nonneg
    (fun p q => abs_blockVector_sub_modelVector_le K p.1 q.1 p.2 q.2) a
  exact ⟨a', h1, fun x i => h2 (x, i)⟩

theorem exists_block_transfer (K : ℕ) (b : ModelHilbert K) :
    ∃ b' : BlockHilbert K, ‖b'‖ ≤ ‖b‖ ∧ ∀ x i,
      |⟪b, modelVector K x i⟫ - ⟪b', blockVector K x i⟫| ≤ Real.sqrt kernelBound * ‖b‖ := by
  obtain ⟨b', h1, h2⟩ := exists_transfer (fun p : (ℝ × ℝ × ℝ) × Fin 2 => modelVector K p.1 p.2)
    (fun p => blockVector K p.1 p.2) kernelBound_nonneg
    (fun p q => by
      rw [abs_sub_comm]
      exact abs_blockVector_sub_modelVector_le K p.1 q.1 p.2 q.2) b
  exact ⟨b', h1, fun x i => h2 (x, i)⟩

end

end B0207
