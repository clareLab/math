module

public import B0190.Pictures.MatchedBoundaries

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
  {S : Finset (Fin Δ.val.cells)} {U : Finset (Fin Γ.val.cells)}
  {e : Δ.val.Frontier S ≃ Γ.val.Frontier U} {b : Δ.val.Frontier S → GL V k}
  {H : Δ.val.Edge → Γ.val.Edge → GL V k → Prop} {δ : ℝ}

def MatchesEnd {Δ Γ : Diagram P G a a} (H : Δ.Edge → Γ.Edge → GL V k → Prop)
    (ρ : ((x : α) × G x) → GL V k) (δ : ℝ) : Prop :=
  ∀ s t X, H s t X → (Γ.edge t).val.1 = none →
    (Δ.edge s).val = (none, (Γ.edge t).val.2) ∧ LabelAgreement ρ δ s t X

theorem LabelAgreement.of_eq {Δ Γ : Diagram P G a a} {s : Δ.Edge} {t : Γ.Edge}
    (ρ : ((x : α) × G x) → GL V k) (hδ : 0 ≤ δ) (h : Δ.label s = Γ.label t) :
    LabelAgreement (Δ := Δ) (Γ := Γ) ρ δ s t 1 := by
  rw [LabelAgreement, h, one_mul, sub_self, Matrix.rank_zero, Nat.cast_zero]
  positivity

theorem Matched.finish {e : Δ.val.Frontier Finset.univ ≃ Γ.val.Frontier Finset.univ}
    {b : Δ.val.Frontier Finset.univ → GL V k}
    (hm : Matched e b H) (he : MatchesEnd H ρ δ) (hδ : 0 ≤ δ) :
    rankDistance (R.lastMatrix ρ Δ) (R.connection Δ Γ e b * R.lastMatrix ρ Γ) ≤
      Fintype.card Δ.val.Edge * (δ * D) := by
  refine R.last_connection ρ b ?_ ?_ hδ
  · intro j
    obtain ⟨s, hs⟩ := e.surjective (Γ.val.endEquiv j)
    have ht : Γ.val.edge (e s).val = ⟨(none, j), j.isLt⟩ := by
      rw [hs]
      exact Γ.val.edge.apply_symm_apply _
    have hh := (he _ _ _ (hm s) (by rw [ht])).1
    rw [ht] at hh
    have hu : Δ.val.endEquiv j = s := by
      apply Subtype.ext
      exact Δ.val.edge.symm_apply_eq.mpr (Subtype.ext hh.symm)
    rw [hu, hs]
  · intro s
    refine (he _ _ _ (hm s) ?_).2
    cases h : (Γ.val.edge (e s).val).val.1 with
    | none => rfl
    | some j => exact ((e s).property.2 j h (Finset.mem_univ _)).elim

theorem rankDistance_end {A B C X Y : GL (Fin D) k} {x y : ℝ}
    (h : rankDistance (A * C) B ≤ x) (h' : rankDistance X (C * Y) ≤ y) :
    rankDistance (A * X) (B * Y) ≤ x + y := by
  rw [add_comm]
  refine (rankDistance_triangle _ (A * (C * Y)) _).trans (add_le_add ?_ ?_)
  · rw [rankDistance_mul_left]; exact h'
  · rw [← mul_assoc, rankDistance_mul_right]; exact h

theorem Matched.suffix [Nonempty V] [NeZero N] (hm : Matched e b H)
    {l : List (Fin Δ.val.cells)} {r : List (Fin Γ.val.cells)}
    (hl : Segment (Δ := Δ.val) S l Finset.univ) (hr : Segment (Δ := Γ.val) U r Finset.univ)
    (hδ : 0 ≤ δ) (hc : List.Forall₂ (MatchesCell H ρ δ) l r) (ht : MatchesEnd H ρ δ) :
    rankDistance (orderProduct (R.matrixStep ρ Δ) S l * R.lastMatrix ρ Δ)
      (R.connection Δ Γ e b * (orderProduct (R.matrixStep ρ Γ) U r * R.lastMatrix ρ Γ)) ≤
      l.length * stepBound Δ.val M D δ + Fintype.card Δ.val.Edge * (δ * D) := by
  obtain ⟨f, c, hf, he⟩ := Matched.order (Δ := Δ) (Γ := Γ) R hm hl hr hδ hc
  rw [← mul_assoc (R.connection _ _ _ _)]
  exact rankDistance_end he (Matched.finish (Δ := Δ) (Γ := Γ) R hf ht hδ)

end

end B0190.Statements.Diagram
