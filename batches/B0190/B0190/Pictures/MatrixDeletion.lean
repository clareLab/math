module

public import B0190.Pictures.MatchedDeletion

@[expose] public section

namespace B0190.Statements.Diagram

noncomputable section

open scoped Classical
open CutStep FiniteReadings

variable {α k : Type*} [Field k] {P : Presentation α} {G : α → Type*} [∀ x, Group (G x)]
  {a : List α} {V : Type} [Fintype V] [DecidableEq V] {M N D : ℕ}
  {E : Finset (Diagram P G a a)} {A : RuleModel P V N M} {p : ((x : α) × G x) → Equiv.Perm V}
  {hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ []} (R : FiniteReadings E A p hn D)
  {ρ : ((x : α) × G x) → GL V k} {δ : ℝ} [Nonempty V] [NeZero N]

omit [∀ x, Group (G x)] in
theorem Segment.notMem {Δ : Diagram P G a a} {S T : Finset (Fin Δ.cells)} {l}
    (h : Segment (Δ := Δ) S l T) {i} (hi : i ∈ l) : i ∉ S := by
  induction h with
  | nil => simp at hi
  | cons h ht ih =>
    rcases List.mem_cons.mp hi with rfl | hi
    · exact h.ready.1
    · exact fun he => ih hi (Finset.mem_insert_of_mem he)

private theorem join_pair {B C X Y Z F G H : GL (Fin D) k} {a b c : ℝ}
    (ha : rankDistance (B * H) (G * C) ≤ a) (hb : rankDistance X Y ≤ b)
    (hc : rankDistance Z (H * Y * F) ≤ c) :
    rankDistance (B * Z) (G * (C * (X * F))) ≤ a + (b + c) := by
  have he : rankDistance Z (H * (X * F)) ≤ b + c := by
    rw [add_comm]
    refine (rankDistance_triangle _ _ _).trans (add_le_add hc ?_)
    rw [mul_assoc, rankDistance_mul_left, rankDistance_mul_right, rankDistance_comm]
    exact hb
  rw [← mul_assoc G]
  exact rankDistance_end ha he

namespace FiniteReadings

theorem deletion_order {Δ Γ : E} {i j : Fin Δ.val.cells} (e : DeletionSites Δ.val Γ.val i j)
    {l r : List (Fin Γ.val.cells)}
    (hl : Δ.val.CellOrder ∅ (l.map e.cell ++ i :: j :: r.map e.cell))
    (hr : Γ.val.CellOrder ∅ (l ++ r)) (hδ : 0 ≤ δ) (hp : LabelProducts ρ δ Δ.val Δ.val)
    (hρ : ∀ x, ρ ⟨x, 1⟩ = 1) :
    rankDistance (R.matrixReading ρ Γ (l ++ r))
      (R.matrixReading ρ Δ (l.map e.cell ++ i :: j :: r.map e.cell)) ≤
      Γ.val.cells * stepBound Γ.val M D δ +
        (2 * (1 / (M + 1 : ℝ) * D) + Fintype.card Γ.val.Edge * (δ * D)) := by
  obtain ⟨S, h₁, h₂⟩ := (hl.segment Δ.val.isCut_empty).split
  obtain ⟨W, h₃, h₄⟩ := (hr.segment Γ.val.isCut_empty).split
  obtain ⟨u, b, hu, hb⟩ := Matched.order (Δ := Γ) (Γ := Δ) R e.before_matched h₃ h₁ hδ
    (forall₂_map e.cell _ _ (fun t _ => e.before_cell ρ hδ t))
  have be : b = 1 := funext fun s => (hu s).2
  subst b
  cases h₂ with
  | cons hi ht =>
    cases ht with
    | cons hj ht =>
      have ha (t) (hw : t ∈ r) := e.after_cell ρ hδ hp t (by
        intro w hs he
        have hn := ht.notMem (List.mem_map.mpr ⟨t, hw, rfl⟩)
        exact hn (hj.next w _ _ hs he (by simp)))
      have hc := Matched.suffix (Δ := Γ) (Γ := Δ) R (e.after_matched ρ hi hj hu)
        h₄ ht hδ (forall₂_map e.cell _ _ ha) (e.after_end ρ hδ hp)
      have hd := R.connection_mul Γ Δ Δ u (e.reconnect hi hj)
        (Δ.val.incomingFamily ρ S (some i))
      rw [← hd] at hc
      have hh := DeletionSites.matrix_pair (Δ := Δ) (Γ := Γ) R e hi hj hρ
      have he := join_pair hb hh hc
      have hh' := (rankDistance_mul_left (R.firstMatrix k Γ) _ _).le.trans he
      rw [← mul_assoc _ (R.connection _ _ _ _), R.first_connection] at hh'
      rw [matrixReading_factor, matrixReading_factor, h₃.orderProduct_append,
        h₁.orderProduct_append, orderProduct, orderProduct]
      have hv : Γ.val.cells = l.length + r.length := by simpa using hr.length.symm
      conv_rhs => lhs; lhs; rw [hv, Nat.cast_add]
      simp only [mul_assoc] at hh' ⊢
      exact hh'.trans (by linarith)

theorem matrix_deletion {Δ Γ : Diagram P G a a} (hΔ : Δ ∈ E) (hΓ : Γ ∈ E)
    (h : Δ.IsDipoleDeletion Γ) (hδ : 0 ≤ δ) (hp : LabelProducts ρ δ Δ Δ)
    (hρ : ∀ x, ρ ⟨x, 1⟩ = 1) :
    rankDistance (R.matrix ρ Δ) (R.matrix ρ Γ) ≤
      orderError Δ N M D + (orderError Γ N M D + (Γ.cells * stepBound Γ M D δ +
        (2 * (1 / (M + 1 : ℝ) * D) + Fintype.card Γ.Edge * (δ * D)))) := by
  obtain ⟨i, j, ⟨e⟩⟩ := h.sites hn
  obtain ⟨l, r, hl, hr⟩ := e.orders hn
  have he := R.deletion_order (Δ := ⟨Δ, hΔ⟩) (Γ := ⟨Γ, hΓ⟩) e hl hr hδ hp hρ
  refine (rankDistance_triangle _ _ _).trans (add_le_add (R.matrix_bound ρ hΔ hl) ?_)
  rw [rankDistance_comm]
  exact (rankDistance_triangle _ _ _).trans (add_le_add (R.matrix_bound ρ hΓ hr) he)

end FiniteReadings

end

end B0190.Statements.Diagram
