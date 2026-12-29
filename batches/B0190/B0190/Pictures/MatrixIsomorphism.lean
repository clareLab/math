module

public import B0190.Pictures.MatchedEnds

@[expose] public section

namespace B0190.Statements.Diagram

noncomputable section

open scoped Classical
open CutStep FiniteReadings

variable {α k : Type*} [Field k] {P : Presentation α} {G : α → Type*} {a : List α}
  {V : Type} [Fintype V] [DecidableEq V] {M N D : ℕ} {E : Finset (Diagram P G a a)}
  {A : RuleModel P V N M} {p : ((x : α) × G x) → Equiv.Perm V}
  {hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ []} (R : FiniteReadings E A p hn D)
  (ρ : ((x : α) × G x) → GL V k) {Δ Γ : Diagram P G a a}
  {δ : ℝ}

theorem forall₂_map {X Y : Type*} (f : X → Y) (R : X → Y → Prop)
    (l : List X) (h : ∀ i ∈ l, R i (f i)) : List.Forall₂ R l (l.map f) := by
  induction l with
  | nil => exact .nil
  | cons i l ih =>
    exact .cons (h i (by simp)) (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

namespace Isomorphism

def related (e : Δ.Isomorphism Γ) (s : Δ.Edge) (t : Γ.Edge) (X : GL V k) :=
  t = e.edge s ∧ X = 1

variable (e : Δ.Isomorphism Γ)

theorem matched : Matched (startMatch Δ Γ) 1 (e.related (k := k) (V := V)) := by
  intro s
  obtain ⟨j, rfl⟩ := Δ.startEquiv.surjective s
  exact ⟨by rw [startMatch, Equiv.trans_apply, Equiv.symm_apply_apply, e.start], rfl⟩

theorem matchesCell (hδ : 0 ≤ δ) (i : Fin Δ.cells) :
    MatchesCell e.related ρ δ i (e.cell i) := by
  refine ⟨(e.rule i).symm, ?_, ?_⟩
  · rintro s _ _ ⟨rfl, rfl⟩ ht
    refine ⟨?_, LabelAgreement.of_eq ρ hδ (e.label s).symm⟩
    rw [e.target] at ht ⊢
    obtain ⟨u, hu, he⟩ := Option.map_eq_some_iff.mp ht
    rw [← e.cell.injective he]
    exact Prod.ext hu rfl
  · intro s t hs ht
    refine ⟨Subtype.ext ?_, rfl⟩
    rw [e.source, hs]
    exact Prod.ext ht rfl

theorem matchesEnd (hδ : 0 ≤ δ) : MatchesEnd e.related ρ δ := by
  rintro s _ _ ⟨rfl, rfl⟩ ht
  refine ⟨?_, LabelAgreement.of_eq ρ hδ (e.label s).symm⟩
  rw [e.target] at ht ⊢
  cases h : (Δ.edge s).val.1 with
  | none => exact Prod.ext h rfl
  | some i => simp [h] at ht

end Isomorphism

namespace FiniteReadings

def orderError (Δ : Diagram P G a a) (N M D : ℕ) :=
  ((Δ.cells * (Δ.cells - 1) / 2 : ℕ) : ℝ) *
    (interchangeError Δ M D + ((1 / (N : ℝ) + 2 / (M + 1 : ℝ)) * D + interchangeError Δ M D))

variable [Nonempty V] [NeZero N]

theorem matrix_bound (h : Δ ∈ E) {l} (hl : Δ.CellOrder ∅ l) :
    rankDistance (R.matrix ρ Δ) (R.matrixReading ρ ⟨Δ, h⟩ l) ≤ orderError Δ N M D := by
  rw [matrix_eq _ _ h]
  exact R.matrixReading_distance ρ ⟨Δ, h⟩ Δ.cellOrder_chosen hl

theorem matrix_isomorphic (hΔ : Δ ∈ E) (hΓ : Γ ∈ E) (h : Δ.Isomorphic Γ) (hδ : 0 ≤ δ) :
    rankDistance (R.matrix ρ Δ) (R.matrix ρ Γ) ≤
      (Δ.cells * stepBound Δ M D δ + Fintype.card Δ.Edge * (δ * D)) + orderError Γ N M D := by
  obtain ⟨e⟩ := h.nonempty
  have hl := Δ.cellOrder_chosen
  have hr := e.order_empty hl
  have he := Matched.suffix (Δ := ⟨Δ, hΔ⟩) (Γ := ⟨Γ, hΓ⟩) R e.matched
    (hl.segment Δ.isCut_empty) (hr.segment Γ.isCut_empty) hδ
    (forall₂_map e.cell _ _ (fun i _ => e.matchesCell ρ hδ i)) (e.matchesEnd ρ hδ)
  have hc := R.matrix_bound ρ hΓ hr
  rw [rankDistance_comm] at hc
  refine (rankDistance_triangle _ _ _).trans (add_le_add ?_ hc)
  rw [R.matrix_eq _ hΔ, matrixReading_factor, matrixReading_factor, mul_assoc, mul_assoc]
  have ht := rankDistance_mul_left (R.firstMatrix k ⟨Δ, hΔ⟩) _ _ |>.le.trans he
  rw [← mul_assoc _ (R.connection _ _ _ _), first_connection] at ht
  rwa [show Δ.chosenOrder.length = Δ.cells by simpa using hl.length] at ht

end FiniteReadings

end

end B0190.Statements.Diagram
