module

public import B0190.Pictures.MatrixSeparation
public import B0190.Pictures.LinearTests
public import B0190.Pictures.DiagramTests

@[expose] public section

namespace B0190.Statements.Diagram
open Matrix

noncomputable section

open scoped Classical
open MatrixBlocks

variable {α k : Type*} [Field k] {P : Presentation α} {G : α → Type*} [∀ x, Group (G x)]
  {a : List α} {g : Geometry} {M N D : ℕ} {E : Finset (Diagram P G a a)}
  {V : Type} [Fintype V] [DecidableEq V] {A : RuleModel P V N M}
  {p : ((x : α) × G x) → Equiv.Perm V} {hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ []}

namespace FiniteReadings

variable (R : FiniteReadings E A p hn D) (ρ : ((x : α) × G x) → GL V k)

def matrix (Δ : Diagram P G a a) : GL (Fin D) k :=
  if h : Δ ∈ E then R.matrixReading ρ ⟨Δ, h⟩ Δ.chosenOrder else 1

omit [∀ x, Group (G x)] in
theorem matrix_eq {Δ : Diagram P G a a} (h : Δ ∈ E) :
    R.matrix ρ Δ = R.matrixReading ρ ⟨Δ, h⟩ Δ.chosenOrder := by
  simp [matrix, h]

end FiniteReadings

theorem exists_linear_readings (k : Type*) [Field k]
    (hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ []) {L : Diagram P G a a} (h : IsReducedLoop g L)
    (hs : ∀ c x, ReachableWord P g a c → x ∈ c → B0062.Statements.IsLinearSofic k (G x))
    (E : Finset (Diagram P G a a)) (hl : L ∈ E) :
    ∃ (z : L.Edge → ℕ) (n : ℕ), 0 < n ∧
      ∀ ε : ℝ, 0 < ε → ∀ N M : ℕ, 0 < N → 2 * L.cells * n ≤ M + 1 →
      ∃ (B : L.MatrixBlocks k z (labelsOf E) ε) (A : RuleModel P B.Carrier N M)
        (p : ((x : α) × G x) → Equiv.Perm B.Carrier)
        (D : ℕ) (R : FiniteReadings E A p hn D),
        Nonempty B.Carrier ∧ 0 < D ∧ B.Matches p ∧ (∀ x, p ⟨x, 1⟩ = 1) ∧
          1 / (2 * n : ℝ) * D ≤ matrixLength (R.matrix B.representation L) := by
  obtain ⟨z, hz, he⟩ := exists_edge_flow hn L
  have hw := edge_nonempty hn h
  have hp : 0 < boundaryDenominator L z :=
    pow_pos (Nat.mul_pos (by decide) Fintype.card_pos) _
  refine ⟨z, _, hp, ?_⟩
  intro ε hε N M hN hM
  let : NeZero N := ⟨hN.ne'⟩
  let : Inhabited L.EdgeColour := ⟨(Classical.choice hw, false)⟩
  obtain ⟨B⟩ := exists_matrixBlocks hn h k hs z hz (labelsOf E) (mem_labelsOf hl) hε
  let : Nonempty B.Carrier := ⟨(⟨0, by have := B.pos; omega⟩, ⟨0, Fintype.card_pos⟩)⟩
  obtain ⟨p, hp⟩ := B.exists_matching
  let q : ((x : α) × G x) → Equiv.Perm B.Carrier := fun l => if l.2 = 1 then 1 else p l
  have hq : B.Matches q := by
    intro s j
    by_cases hi : (L.label s).2 = 1
    · simp [q, edgeSign, hi]
    · simpa only [q, ite_eq_right hi] using hp s j
  obtain ⟨A, ha⟩ := B.exists_ruleModel (N := N) hn h he M
  obtain ⟨D, hD, ⟨R⟩⟩ := FiniteReadings.exists_readings E A q hn
  refine ⟨B, A, q, D, R, inferInstance, hD, hq, fun x => by simp [q], ?_⟩
  rw [R.matrix_eq _ hl]
  exact hq.rank_bound hl R h ha L.cellOrder_chosen hM

end

end B0190.Statements.Diagram
