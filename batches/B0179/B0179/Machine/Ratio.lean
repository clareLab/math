module

public import B0179.Machine.Bound
public import B0179.Machine.Compilation

@[expose] public noncomputable section

namespace B0179.Machine

open B0177

open TermSystem RankProfile RingExpr

universe u

set_option maxRecDepth 8192

variable (M : Machine)

theorem equation_eq (e : Equation M.states M.counters) :
    M.equations (Fintype.equivFin _ e) = M.system e :=
  congrArg M.system (Equiv.symm_apply_apply _ _)

theorem equation_left (e : Equation M.states M.counters) :
    (M.system e).1 ∈ support M.equations := by
  have h := left_mem_support M.equations (Fintype.equivFin _ e)
  rw [equation_eq] at h
  exact h

theorem equation_right (e : Equation M.states M.counters) :
    (M.system e).2 ∈ support M.equations := by
  have h := right_mem_support M.equations (Fintype.equivFin _ e)
  rw [equation_eq] at h
  exact h

theorem input_mem : var Letter.inputStart ∈ support M.equations := by
  have h := M.equation_left .inputStartSub
  simp only [system] at h
  exact h

theorem output_mem : var Letter.outputZero ∈ support M.equations := by
  have h := M.equation_right .outputSplit
  simp only [system] at h
  exact mem_support_of_subterm M.equations h (by simp [subterms])

def Approximates (β : ℝ) : Prop :=
  ∀ C : ℝ, ∃ (F : Type u) (_ : Field F) (n : ℕ) (v : Letter M.states M.counters → RM F n n),
    C < (fieldRank F).rank (v .inputStart) ∧
    (fieldRank F).rank (v .outputZero) = β * (fieldRank F).rank (v .inputStart) ∧
    M.defect (fieldRank F) v ≤ 1

variable {M}

theorem sharp {α : ℝ} {β : ℕ → ℝ} (h : ∀ m, M.Approximates.{u} (β m))
    (ht : ∀ ε : ℝ, 0 < ε → ∃ m, 2 * β m < α + ε) :
    Sharp.{u} M.equations .inputStart .outputZero α := by
  intro L ε hε
  obtain ⟨m, hm⟩ := ht ε hε
  have hd : 0 < α + ε - 2 * β m := sub_pos.mpr hm
  obtain ⟨F, _, n, v, hp, hz, he⟩ := h m (L / (α + ε - 2 * β m))
  refine ⟨F, inferInstance, n, v, (div_nonneg (Nat.cast_nonneg _) hd.le).trans_lt hp, ?_⟩
  rw [hz]
  change 2 * _ + (L : ℝ) * M.defect (fieldRank F) v < _
  linarith [(div_lt_iff₀ hd).mp hp, mul_le_mul_of_nonneg_left he (Nat.cast_nonneg L)]

theorem optimalRatio_of_approximation
    (H : ∀ (M : Machine), 0 < M.counters → M.WellFormed →
      ∀ (m T : ℕ) (β : ℝ), M.Computes m T β → M.Approximates.{u} β) :
    ∀ α : ℝ, 0 ≤ α → UpperSemicomputable α → HasOptimalRatio.{u} α := by
  apply optimalRatio_of_unitInterval
  intro α ha h hu
  obtain ⟨M, β, hk, hw, hc, hb, hu', ht⟩ := Program.exists_machine h hu
  exact (matrixBound.{u} hk hw ⟨ha, hu⟩ β hb hu' hc).optimalRatio ha hu (penalty_nonneg _)
    M.input_mem M.output_mem (sharp (fun m => by
      obtain ⟨T, hT⟩ := hc m
      exact H M hk hw m T _ hT) ht)

end B0179.Machine
