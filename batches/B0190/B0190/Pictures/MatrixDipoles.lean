module

public import B0190.Pictures.DipoleSteps

@[expose] public section

namespace B0190.Statements.Diagram.DeletionSites

noncomputable section

open scoped Classical
open CutStep FiniteReadings

variable {α k : Type*} [Field k] {P : Presentation α} {G : α → Type*} [∀ x, Group (G x)]
  {a : List α} {V : Type} [Fintype V] [DecidableEq V] {M N D : ℕ}
  {E : Finset (Diagram P G a a)} {A : RuleModel P V N M} {p : ((x : α) × G x) → Equiv.Perm V}
  {hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ []}
  (R : FiniteReadings E A p hn D) {Δ Γ : E}
  {S T U : Finset (Fin Δ.val.cells)} {i j : Fin Δ.val.cells}
  (e : DeletionSites Δ.val Γ.val i j) (h : Δ.val.CutStep S i T) (g : Δ.val.CutStep T j U)
  {ρ : ((x : α) × G x) → GL V k} {δ : ℝ}


theorem matrix_pair [Nonempty V] [NeZero N] (hρ : ∀ x, ρ ⟨x, 1⟩ = 1) :
    rankDistance (R.matrixStep ρ Δ S i * R.matrixStep ρ Δ T j)
      (R.connection Δ Δ (e.reconnect h g) (Δ.val.incomingFamily ρ S (some i))) ≤
        2 * (1 / (M + 1 : ℝ) * D) := by
  have he : Δ.val.incomingFamily ρ T (some j) = 1 := by
    funext w
    unfold incomingFamily
    split
    · rename_i hw
      have hh := (e.middle w.val (e.before _ hw)).2
      have hl : Δ.val.label w.val = ⟨(Δ.val.label w.val).1, 1⟩ := congrArg (Sigma.mk _) hh
      exact (congrArg ρ hl).trans (hρ _)
    · rfl
  rw [matrixStep_eq, matrixStep_eq, labelMatrix, labelMatrix, he, map_one, one_mul,
    connection, mul_assoc, rankDistance_mul_left]
  exact pair_distance (Δ := Δ) (Γ := Γ) R.unlabelled e h g

end

end B0190.Statements.Diagram.DeletionSites
