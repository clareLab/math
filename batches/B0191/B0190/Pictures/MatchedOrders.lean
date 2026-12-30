module

public import B0190.Pictures.MatchedEstimates

@[expose] public section

namespace B0190.Statements.Diagram

noncomputable section

open scoped Classical
open CutStep FiniteReadings

variable {α k : Type*} [Field k] {P : Presentation α} {G : α → Type*} {a : List α}
  {V : Type} [Fintype V] [DecidableEq V] {M N D : ℕ} {E : Finset (Diagram P G a a)}
  {A : RuleModel P V N M} {p : ((x : α) × G x) → Equiv.Perm V}
  {hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ []} (R : FiniteReadings E A p hn D)
  {ρ : ((x : α) × G x) → GL V k} {Δ Γ : E}
  {S T : Finset (Fin Δ.val.cells)} {U W : Finset (Fin Γ.val.cells)}
  {e : Δ.val.Frontier S ≃ Γ.val.Frontier U} {b : Δ.val.Frontier S → GL V k}
  {H : Δ.val.Edge → Γ.val.Edge → GL V k → Prop} {δ : ℝ}

inductive Segment {Δ : Diagram P G a a} :
    Finset (Fin Δ.cells) → List (Fin Δ.cells) → Finset (Fin Δ.cells) → Prop
  | nil {S : Finset (Fin Δ.cells)} : Segment (Δ := Δ) S [] S
  | cons {S T : Finset (Fin Δ.cells)} {l i} :
      Δ.CutStep S i (insert i S) → Segment (Δ := Δ) (insert i S) l T →
        Segment (Δ := Δ) S (i :: l) T

variable {l : List (Fin Δ.val.cells)} {r : List (Fin Γ.val.cells)}

theorem CellOrder.segment {Δ : Diagram P G a a} {S : Finset (Fin Δ.cells)} {l}
    (hl : Δ.CellOrder S l) (hs : Δ.IsCut S) : Segment (Δ := Δ) S l Finset.univ := by
  induction hl with
  | nil => exact .nil
  | cons hi _ ih => exact .cons ⟨hs, hi, rfl⟩ (ih (hs.insert hi))

theorem Segment.split {Δ : Diagram P G a a} {S T : Finset (Fin Δ.cells)} {l r}
    (h : Segment (Δ := Δ) S (l ++ r) T) :
    ∃ U, Segment (Δ := Δ) S l U ∧ Segment (Δ := Δ) U r T := by
  induction l generalizing S with
  | nil => exact ⟨_, .nil, h⟩
  | cons i l ih =>
    cases h with
    | cons h ht =>
      obtain ⟨U, hu, he⟩ := ih ht
      exact ⟨U, .cons h hu, he⟩

theorem Segment.orderProduct_append {Δ : Diagram P G a a} {S T : Finset (Fin Δ.cells)} {l}
    (h : Segment (Δ := Δ) S l T) {K : Type*} [Group K] (f : Finset (Fin Δ.cells) → Fin Δ.cells → K)
    (r : List (Fin Δ.cells)) : orderProduct f S (l ++ r) =
      orderProduct f S l * orderProduct f T r := by
  induction h with
  | nil => simp [orderProduct]
  | cons h ht ih => rw [List.cons_append, orderProduct, ih, orderProduct, mul_assoc]

theorem rankDistance_square_mul {A B C D' F G H : GL (Fin D) k} {x y : ℝ}
    (h : rankDistance (A * G) (F * B) ≤ x)
    (h' : rankDistance (C * H) (G * D') ≤ y) :
    rankDistance (A * C * H) (F * (B * D')) ≤ x + y := by
  rw [mul_assoc, ← mul_assoc F, add_comm]
  refine (rankDistance_triangle _ (A * (G * D')) _).trans (add_le_add ?_ ?_)
  · rw [rankDistance_mul_left]
    exact h'
  · rw [← mul_assoc, rankDistance_mul_right]
    exact h

theorem Matched.order [Nonempty V] [NeZero N] (hm : Matched e b H)
    (hl : Segment (Δ := Δ.val) S l T) (hr : Segment (Δ := Γ.val) U r W)
    (hδ : 0 ≤ δ) (hc : List.Forall₂ (MatchesCell H ρ δ) l r) :
    ∃ (f : Δ.val.Frontier T ≃ Γ.val.Frontier W) (c : Δ.val.Frontier T → GL V k),
      Matched f c H ∧ rankDistance
        (orderProduct (R.matrixStep ρ Δ) S l * R.connection Δ Γ f c)
        (R.connection Δ Γ e b * orderProduct (R.matrixStep ρ Γ) U r) ≤
          l.length * stepBound Δ.val M D δ := by
  induction hc generalizing S U with
  | nil =>
    cases hl
    cases hr
    exact ⟨e, b, hm, by simp [rankDistance, orderProduct]⟩
  | cons h hc ih =>
    cases hl with
    | cons h₁ hl =>
      cases hr with
      | cons h₂ hr =>
        obtain ⟨f, c, hf, he⟩ := Matched.advance (Δ := Δ) (Γ := Γ) R h₁ h₂ hm h hδ
        obtain ⟨g, u, hg, hu⟩ := ih hf hl hr
        refine ⟨g, u, hg, ?_⟩
        rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
        exact rankDistance_square_mul he hu

end

end B0190.Statements.Diagram
