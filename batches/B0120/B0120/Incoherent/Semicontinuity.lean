module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

namespace B0120

open Module Matrix

variable {m n : Type*} [Fintype m] [Fintype n]

omit [Fintype m] in
theorem exists_linearIndependent_mulVec (A : Matrix m n ℂ) :
    ∃ v : Fin A.rank → n → ℂ, LinearIndependent ℂ fun i => A *ᵥ v i := by
  set W := LinearMap.range A.mulVecLin
  have hb : finrank ℂ W = A.rank := rfl
  let b := Module.finBasisOfFinrankEq ℂ W hb
  have hv : ∀ i, ∃ v, A.mulVecLin v = (b i : m → ℂ) := fun i => LinearMap.mem_range.1 (b i).2
  choose v hv using hv
  refine ⟨v, ?_⟩
  have h := b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  convert h using 1
  funext i
  exact hv i

omit [Fintype m] in
theorem le_rank_of_linearIndependent_mulVec {k : ℕ} (B : Matrix m n ℂ) (v : Fin k → n → ℂ)
    (hB : LinearIndependent ℂ fun i => B *ᵥ v i) : k ≤ B.rank := by
  have hB' : LinearIndependent ℂ (fun i => (⟨B *ᵥ v i, v i, rfl⟩ :
      LinearMap.range B.mulVecLin)) :=
    LinearIndependent.of_comp (LinearMap.range B.mulVecLin).subtype hB
  have h1 := hB'.fintype_card_le_finrank
  rw [Fintype.card_fin] at h1
  exact h1

theorem isOpen_setOf_lt_rank (r : ℕ) : IsOpen {A : Matrix m n ℂ | r < A.rank} := by
  rw [isOpen_iff_forall_mem_open]
  intro A hA
  obtain ⟨v, hv⟩ := exists_linearIndependent_mulVec A
  have hc : Continuous fun B : Matrix m n ℂ => fun i => B *ᵥ v i :=
    continuous_pi fun i => continuous_id.matrix_mulVec continuous_const
  have hopen : IsOpen ((fun B : Matrix m n ℂ => fun i => B *ᵥ v i) ⁻¹'
      {f : Fin A.rank → m → ℂ | LinearIndependent ℂ f}) :=
    isOpen_setOfPred_linearIndependent.preimage hc
  refine ⟨_, fun B hB => ?_, hopen, hv⟩
  have hB' : LinearIndependent ℂ fun i => B *ᵥ v i := hB
  have hA' : r < A.rank := hA
  show r < B.rank
  exact lt_of_lt_of_le hA' (le_rank_of_linearIndependent_mulVec B v hB')

theorem isClosed_setOf_rank_le (r : ℕ) : IsClosed {A : Matrix m n ℂ | A.rank ≤ r} := by
  have h := (isOpen_setOf_lt_rank (m := m) (n := n) r).isClosed_compl
  convert h using 1
  ext A
  simp

end B0120
