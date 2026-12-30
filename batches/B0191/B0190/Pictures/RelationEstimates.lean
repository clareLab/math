module

public import B0190.Pictures.DeletionErrors

@[expose] public section

namespace B0190.Statements.Diagram.FiniteReadings

noncomputable section

open scoped Classical
open B0062

variable {α : Type*} {P : Presentation α} {G : α → Type*} [∀ x, Group (G x)]
  {a : List α} {M N D : ℕ} {E : Finset (Diagram P G a a)} {L : Diagram P G a a}
  {ε : ℝ} {z : L.Edge → ℕ} {B : L.PermutationBlocks z (labelsOf E) ε}
  {A : RuleModel P B.Carrier N M} {hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ []}
  {Δ Γ : Diagram P G a a} [NeZero N] [Nonempty B.Carrier]
  (R : FiniteReadings E A B.labelPermutation hn D)

theorem deletion_bound (hΔ : Δ ∈ E) (hΓ : Γ ∈ E) (h : Δ.IsDipoleDeletion Γ)
    (hε : 0 ≤ ε) :
    (hammingDist (R.permutation Δ) (R.permutation Γ) : ℝ) ≤
      ((Δ.cells * (Δ.cells - 1) / 2 : ℕ) : ℝ) *
        ((1 / (N : ℝ) + 2 / (M + 1 : ℝ)) * D) +
      (Δ.cells * (1 / (M + 1 : ℝ)) * D + Fintype.card Γ.Edge * (ε * D) +
      ((Γ.cells * (Γ.cells - 1) / 2 : ℕ) : ℝ) *
        ((1 / (N : ℝ) + 2 / (M + 1 : ℝ)) * D)) := by
  obtain ⟨i, j, ⟨e⟩⟩ := h.sites hn
  obtain ⟨l, k, hl, hk⟩ := e.orders hn
  have he := DeletionSites.deletion_distance (Δ := ⟨Δ, hΔ⟩) (Γ := ⟨Γ, hΓ⟩)
    (l := l) (k := k) e R hl hk hε
  have hu := R.permutation_bound hΔ hl
  have hv := R.permutation_bound hΓ hk
  rw [hammingDist_comm] at hv
  have ht (x y z : Equiv.Perm (Fin D)) :
      (hammingDist x z : ℝ) ≤ hammingDist x y + (hammingDist y z : ℝ) := by
    exact_mod_cast hammingDist_triangle x y z
  exact (ht _ _ _).trans (add_le_add hu ((ht _ _ _).trans (add_le_add he hv)))

def complexity (Δ : Diagram P G a a) :=
  Δ.cells + Fintype.card Δ.Edge + Δ.cells * (Δ.cells - 1) / 2

def bound (E : Finset (Diagram P G a a)) := 1 + a.length + E.sup complexity

omit [NeZero N] [Nonempty B.Carrier] [∀ x, Group (G x)] in
theorem bound_pos (E : Finset (Diagram P G a a)) : 0 < (bound E : ℝ) := by
  unfold bound
  positivity

theorem respectsRelations (hε : 0 < ε) :
    RespectsRelations E R.permutation
      (4 * bound E * (ε + 1 / (N : ℝ) + 2 / (M + 1 : ℝ)) * D) := by
  let c := (bound E : ℝ)
  let d := ε + 1 / (N : ℝ) + 2 / (M + 1 : ℝ)
  have hc : 0 < c := bound_pos E
  have hd : 0 ≤ d := by unfold d; positivity
  have hk : 1 / (M + 1 : ℝ) ≤ d := by
    unfold d
    have hu : 0 ≤ 1 / (N : ℝ) := by positivity
    have ht : 0 ≤ 1 / (M + 1 : ℝ) := by positivity
    rw [show 2 / (M + 1 : ℝ) = 2 * (1 / (M + 1 : ℝ)) by ring]
    linarith
  have hm : ε ≤ d := by
    unfold d
    exact le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))
  have hs : 1 / (N : ℝ) + 2 / (M + 1 : ℝ) ≤ d := by
    unfold d
    rw [add_assoc]
    exact le_add_of_nonneg_left hε.le
  have h₀ : 0 ≤ c * d * D := by positivity
  have hb (X : Diagram P G a a) (hx : X ∈ E) :
      X.cells * (1 / (M + 1 : ℝ)) * D ≤ c * d * D ∧
      Fintype.card X.Edge * (ε * D) ≤ c * d * D ∧
      ((X.cells * (X.cells - 1) / 2 : ℕ) : ℝ) *
        ((1 / (N : ℝ) + 2 / (M + 1 : ℝ)) * D) ≤ c * d * D := by
    have ht : complexity X ≤ E.sup complexity := Finset.le_sup hx
    change X.cells + Fintype.card X.Edge + X.cells * (X.cells - 1) / 2 ≤ E.sup complexity at ht
    have hx₁ : (X.cells : ℝ) ≤ c := by
      unfold c bound
      exact_mod_cast (show X.cells ≤ 1 + a.length + E.sup complexity by omega)
    have hx₂ : (Fintype.card X.Edge : ℝ) ≤ c := by
      unfold c bound
      exact_mod_cast (show Fintype.card X.Edge ≤ 1 + a.length + E.sup complexity by omega)
    have hx₃ : ((X.cells * (X.cells - 1) / 2 : ℕ) : ℝ) ≤ c := by
      unfold c bound
      exact_mod_cast (show X.cells * (X.cells - 1) / 2 ≤ 1 + a.length + E.sup complexity by omega)
    rw [← mul_assoc (Fintype.card X.Edge : ℝ), ← mul_assoc _ (_ + _ : ℝ) (D : ℝ)]
    exact ⟨by gcongr, by gcongr, by gcongr⟩
  have ha : a.length * (ε * D) ≤ c * d * D := by
    have h : (a.length : ℝ) ≤ c := by
      unfold c bound
      exact_mod_cast (show a.length ≤ 1 + a.length + E.sup complexity by omega)
    rw [← mul_assoc]
    gcongr
  constructor
  · intro X hx Y hy h
    apply (R.isomorphic_bound hx hy h).trans
    change _ ≤ 4 * c * d * D
    linarith only [h₀, (hb X hx).1, (hb Y hy).2.2]
  · intro X hx Y hy h
    apply (R.deletion_bound hx hy h hε.le).trans
    change _ ≤ 4 * c * d * D
    linarith only [(hb X hx).1, (hb Y hy).2.1, (hb X hx).2.2, (hb Y hy).2.2]
  · intro X hx Y hy Z hz h
    apply (R.composite_bound hx hy hz h).trans
    change _ ≤ 4 * c * d * D
    linarith only [(hb X hx).1, (hb Y hy).1, ha, (hb Z hz).2.2]

end

end B0190.Statements.Diagram.FiniteReadings
