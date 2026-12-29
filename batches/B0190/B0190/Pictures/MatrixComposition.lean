module

public import B0190.Pictures.MatchedComposite

@[expose] public section

namespace B0190.Statements.Diagram

noncomputable section

open scoped Classical
open FiniteReadings

variable {α k : Type*} [Field k] {P : Presentation α} {G : α → Type*} [∀ x, Group (G x)]
  {a : List α} {V : Type} [Fintype V] [DecidableEq V] {M N D : ℕ}
  {E : Finset (Diagram P G a a)} {A : RuleModel P V N M} {p : ((x : α) × G x) → Equiv.Perm V}
  {hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ []} (R : FiniteReadings E A p hn D)
  {ρ : ((x : α) × G x) → GL V k} {δ : ℝ} [Nonempty V] [NeZero N]

theorem forall₂_map_left {X Y : Type*} (f : X → Y) (R : Y → X → Prop)
    (l : List X) (h : ∀ i ∈ l, R (f i) i) : List.Forall₂ R (l.map f) l := by
  induction l with
  | nil => exact .nil
  | cons i l ih =>
    exact .cons (h i (by simp)) (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

private theorem distance_join {A B C D' E F G H J K : GL (Fin D) k} {x y : ℝ}
    (h₁ : rankDistance (B * H) (J * C) ≤ x)
    (h₂ : rankDistance D' (K * E) ≤ y)
    (h₃ : A * J = F) (h₄ : K = H * G) :
    rankDistance (A * B * D') (F * C * G * E) ≤ x + y := by
  subst K F
  have he := rankDistance_end (y := y) h₁ (Y := G * E) (X := D') (by rw [← mul_assoc]; exact h₂)
  simpa only [mul_assoc] using (rankDistance_mul_left A _ _).le.trans he

namespace FiniteReadings

theorem composite_order {Δ Γ Θ : E} (e : CompositeSites Δ.val Γ.val Θ.val)
    {l : List (Fin Δ.val.cells)} {r : List (Fin Γ.val.cells)}
    (hl : Δ.val.CellOrder ∅ l) (hr : Γ.val.CellOrder ∅ r) (hδ : 0 ≤ δ)
    (hp : LabelProducts ρ δ Δ.val Γ.val) :
    rankDistance (R.matrixReading ρ Θ (l.map e.first ++ r.map e.second))
      (R.matrixReading ρ Δ l * R.matrixReading ρ Γ r) ≤
      l.length * stepBound Θ.val M D δ +
        (r.length * stepBound Θ.val M D δ + Fintype.card Θ.val.Edge * (δ * D)) := by
  have ht := (e.order hl hr).segment Θ.val.isCut_empty
  obtain ⟨S, h₁, h₂⟩ := ht.split
  obtain ⟨u, b, hu, hb⟩ := Matched.order (Δ := Θ) (Γ := Δ) R e.first_matched h₁
    (hl.segment Δ.val.isCut_empty) hδ (forall₂_map_left e.first _ _
      (fun i _ => e.first_matches ρ hδ i))
  have he : b = 1 := funext fun s => (hu s).2
  subst b
  have hc := Matched.suffix (Δ := Θ) (Γ := Γ) R (e.second_matched ρ hu)
    h₂ (hr.segment Γ.val.isCut_empty) hδ (forall₂_map_left e.second _ _
      (fun i _ => e.second_matches ρ hδ hp i)) (e.end_matches ρ hδ hp)
  rw [List.length_map] at hb hc
  have hk := R.connection_mul Θ Δ Γ u (seam Δ.val Γ.val)
    (Δ.val.incomingFamily ρ Finset.univ none)
  rw [R.connection_seam] at hk
  have hj := distance_join hb hc (R.first_connection (k := k) Θ Δ) hk.symm
  rw [matrixReading_factor, matrixReading_factor, matrixReading_factor,
    h₁.orderProduct_append]
  simpa only [mul_assoc] using hj

theorem matrix_composite {Δ Γ Θ : Diagram P G a a} (hΔ : Δ ∈ E) (hΓ : Γ ∈ E)
    (hΘ : Θ ∈ E) (h : Δ.IsComposite Γ Θ) (hδ : 0 ≤ δ) (hp : LabelProducts ρ δ Δ Γ) :
    rankDistance (R.matrix ρ Δ * R.matrix ρ Γ) (R.matrix ρ Θ) ≤
      orderError Θ N M D + (Δ.cells * stepBound Θ M D δ +
        (Γ.cells * stepBound Θ M D δ + Fintype.card Θ.Edge * (δ * D))) := by
  obtain ⟨e⟩ := h.sites
  have he := R.composite_order (Δ := ⟨Δ, hΔ⟩) (Γ := ⟨Γ, hΓ⟩) (Θ := ⟨Θ, hΘ⟩)
    e Δ.cellOrder_chosen Γ.cellOrder_chosen hδ hp
  rw [show Δ.chosenOrder.length = Δ.cells by simpa using Δ.cellOrder_chosen.length,
    show Γ.chosenOrder.length = Γ.cells by simpa using Γ.cellOrder_chosen.length] at he
  rw [rankDistance_comm, R.matrix_eq _ hΔ, R.matrix_eq _ hΓ]
  exact (rankDistance_triangle _ _ _).trans (add_le_add
    (R.matrix_bound ρ hΘ (e.order Δ.cellOrder_chosen Γ.cellOrder_chosen)) he)

end FiniteReadings

end

end B0190.Statements.Diagram
