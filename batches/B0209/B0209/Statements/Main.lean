module

public import B0189.Statements.Main

@[expose] public section

noncomputable section

namespace B0209

open B0189.Statements

def squareConfusable (s t : SquareOutcome) : Prop :=
  s = t ∨ (s.1 ≠ t.1 ∧ ¬ squareDisagreement s t ∧ ¬ squareDisagreement t s)

abbrev sixteenOutcome (s : SquareOutcome) : Prop :=
  (s.1.val = 0 ∧ (s.2 = (false, true) ∨ s.2 = (true, false))) ∨ s.1.val = 1 ∨ s.1.val = 2 ∨
    (3 ≤ s.1.val ∧ s.2.1 = false)

def cloneGraph (m : SquareOutcome → ℕ) : Graph :=
  ofRelation (fun x y : (Σ s : SquareOutcome, Fin (m s)) => x = y ∨
      (x.1 ≠ y.1 ∧ squareConfusable x.1 y.1))
    (fun _ => Or.inl rfl) (by
      rintro x y (h | ⟨h, u | ⟨v, p, r⟩⟩)
      · exact Or.inl h.symm
      · exact absurd u h
      · exact Or.inr ⟨Ne.symm h, Or.inr ⟨Ne.symm v, r, p⟩⟩)

def seventeenGraph : Graph := cloneGraph fun s => if sixteenOutcome s then
    (if s = (3, false, false) then 2 else 1) else 0

/-- R0569 Exact ranks of the complement of the magic square graph: in the magic square of R0505 let
  S consist of (+,−,−) and (−,+,−) in the first row, the eight outcomes of the second and third rows
  and the six column outcomes with top sign +. The maximum of Re τ(∑_{s∈S} p_s) over unital
  C*-algebras A, tracial states τ on A and families (p_s) in A indexed by the 24 outcomes is 4
  under the following constraints on S. The p_s are positive contractions in the first row and
  projections elsewhere, with p_s p_t = 0 for nonconfusable s,t unless both are in the first row.
  For multiplicities m_s ∈ ℕ on the 24 outcomes and a permutation g preserving confusability with
  M = ∑_{s∈S} m_{g(s)} > 0, the graph built as in R0505 with m_s copies of each outcome s has
  tracial rank of the complement at least M/4. On the 1440-vertex graph of R0505 the tracial,
  approximate projective and projective ranks of the complement (R0503, R0504) all equal 241, and
  its exponential Petz–Rényi graph radius satisfies 240 ≤ ϑ_a ≤ 241 − min(1, 1/(a−1))/4 for every
  real a > 1, ϑ₂ ≤ (80328 − 342√1018)/289, and for every real a > 1 some b > a has ϑ_a < ϑ_b -/
def MagicSquareRanksAndRadii : Prop :=
  IsGreatest {x : ℝ | ∃ (A : Type) (_ : CStarAlgebra A) (τ : TracialState A)
      (p : SquareOutcome → A),
      (∀ s, sixteenOutcome s → s.1.val = 0 → ∃ b : A, p s = star b * b ∧ ‖b‖ ≤ 1) ∧
      (∀ s, sixteenOutcome s → s.1.val ≠ 0 → IsStarProjection (p s)) ∧
      (∀ s t, sixteenOutcome s → sixteenOutcome t → ¬ (s.1.val = 0 ∧ t.1.val = 0) →
        ¬ squareConfusable s t → p s * p t = 0) ∧
      x = (∑ s with sixteenOutcome s, τ.toLinearMap (p s)).re} 4 ∧
    (∀ (m : SquareOutcome → ℕ) (g : SquareOutcome ≃ SquareOutcome),
      (∀ s t, squareConfusable (g s) (g t) ↔ squareConfusable s t) →
      0 < ∑ s with sixteenOutcome s, m (g s) →
      ((∑ s with sixteenOutcome s, m (g s) : ℕ) : ℝ) / 4 ≤
        complementTracialRank (cloneGraph m)) ∧
    ∀ G, IsMagicSquareGraph G →
      complementTracialRank G = 241 ∧ complementApproximateProjectiveRank G = 241 ∧
        complementProjectiveRank G = 241 ∧
        (∀ a : ℝ, 1 < a → 240 ≤ petzRenyiRadius a G ∧
          petzRenyiRadius a G ≤ 241 - min 1 (a - 1)⁻¹ / 4) ∧
        petzRenyiRadius 2 G ≤ (80328 - 342 * Real.sqrt 1018) / 289 ∧
        ∀ a : ℝ, 1 < a → ∃ b, a < b ∧ petzRenyiRadius a G < petzRenyiRadius b G

/-- R0570 A 17-vertex graph separating the order-two Petz–Rényi radius from the ranks of the
  complement: the graph built as in R0505 with one copy of each of the sixteen outcomes of R0569
  except two copies of the first-column outcome (+,+,+) has 17 vertices, tracial, approximate
  projective and projective ranks of the complement equal to 17/4, exponential Petz–Rényi graph
  radius ϑ₂ ≤ 16114/3795 and ϑ_a ≤ 17/4 − min(1, 1/(a−1))/1024 for every real a > 1, and ϑ₂ < ϑ_a
  for all sufficiently large a -/
def SeventeenVertexSeparation : Prop :=
  seventeenGraph.n = 17 ∧ complementTracialRank seventeenGraph = 17 / 4 ∧
    complementApproximateProjectiveRank seventeenGraph = 17 / 4 ∧
    complementProjectiveRank seventeenGraph = 17 / 4 ∧
    petzRenyiRadius 2 seventeenGraph ≤ 16114 / 3795 ∧
    (∀ a : ℝ, 1 < a → petzRenyiRadius a seventeenGraph ≤ 17 / 4 - min 1 (a - 1)⁻¹ / 1024) ∧
    ∃ a₀ : ℝ, ∀ a, a₀ ≤ a → petzRenyiRadius 2 seventeenGraph < petzRenyiRadius a seventeenGraph

end B0209
