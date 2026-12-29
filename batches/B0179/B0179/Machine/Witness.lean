module

public import B0179.Machine.Equations
public import B0179.Machine.Ratio

@[expose] public noncomputable section

namespace B0179.Machine

open B0177

open Matrix

universe u

open RingExpr

variable {M : Machine} {m t n : ℕ} {β : ℝ} {d : Multiplicity M m t β}

namespace Multiplicity.Layout

variable (A : d.Layout n) (F : Type u) [Field F] [CharZero F] (c : Binary.Clock n)

theorem assignment_defect (hk : 0 < M.counters) (hw : M.WellFormed)
    (hr : M.Run (M.initial m) t) (hl : M.config (M.initial m) t = (M.final, M.initial m)) :
    M.defect (fieldRank F) (A.assignment F c) = 1 := by
  let e : Equation M.states M.counters := .clockStepCover
  let f := Fintype.equivFin (Equation M.states M.counters)
  unfold defect
  rw [Finset.sum_eq_single (f e)]
  · rw [show M.equations (f e) = M.system .clockStepCover from M.equation_eq e]
    simp only [system, eval, eval_sumFin, assignment]
    exact c.step_error F
  · intro j _ hj
    have hne : f.symm j ≠ e := fun h => hj ((f.apply_symm_apply j).symm.trans (congrArg f h))
    have h := A.satisfies F c hk hw hr hl (f.symm j) hne
    rw [show M.equations j = M.system (f.symm j) from rfl, h, sub_self, SylvesterRank.rank_zero]
  · simp

omit [CharZero F] in
theorem assignment_start :
    (fieldRank F).rank (A.assignment F c .inputStart) = d.start := by
  rw [assignment, rank_projection F _ _ (A.blockEquiv .input (by decide) 0 (Nat.zero_le _))]
  simp [count]

omit [CharZero F] in
theorem assignment_result :
    (fieldRank F).rank (A.assignment F c .outputZero) = d.result := by
  rw [assignment, rank_projection F _ _ (A.blockEquiv .output (by decide) 0 (Nat.zero_le _))]
  simp [count]

end Multiplicity.Layout

theorem Computes.witness (F : Type u) [Field F] [CharZero F]
    (hk : 0 < M.counters) (hw : M.WellFormed) (h : M.Computes m t β) (C : ℝ) :
    ∃ (n : ℕ) (v : Letter M.states M.counters → RM F n n),
      C < (fieldRank F).rank (v .inputStart) ∧
      (fieldRank F).rank (v .outputZero) = β * (fieldRank F).rank (v .inputStart) ∧
      M.defect (fieldRank F) v = 1 := by
  obtain ⟨d, hd⟩ := h.multiplicity C
  obtain ⟨n, ⟨c⟩, ⟨A⟩⟩ := d.exists_layout
  refine ⟨n, A.assignment F c, ?_, ?_, A.assignment_defect F c hk hw h.run h.last⟩
  · rwa [A.assignment_start]
  · rw [A.assignment_start, A.assignment_result, d.ratio]

theorem Computes.approximates (hk : 0 < M.counters) (hw : M.WellFormed)
    (h : M.Computes m t β) : M.Approximates.{u} β := by
  intro C
  let F := ULift.{u} ℚ
  let fld : Field F := (Equiv.ulift : F ≃ ℚ).field
  have cz : @CharZero F fld.toAddMonoidWithOne := ⟨fun i j he => by
    have h' : (i : ℚ) = (j : ℚ) := congrArg (fun x : F => x.down) he
    exact_mod_cast h'⟩
  obtain ⟨n, v, h₁, h₂, h₃⟩ := @Computes.witness M m t β F fld cz hk hw h C
  exact ⟨F, fld, n, v, h₁, h₂, h₃.le⟩

theorem regularOptimalRatio :
    ∀ α : ℝ, 0 ≤ α → RankProfile.UpperSemicomputable α → RankProfile.HasOptimalRatio.{u} α :=
  optimalRatio_of_approximation fun _ hk hw _ _ _ h => h.approximates hk hw

end B0179.Machine
