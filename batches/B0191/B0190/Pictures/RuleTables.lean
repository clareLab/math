module

public import B0190.Pictures.Balance
public import B0190.Pictures.Matching

@[expose] public section

namespace B0190.Statements.Diagram

noncomputable section

variable {α T V : Type*} {P : Presentation α} {G : α → Type*} [∀ x, Group (G x)]
  {a : List α} {L : Diagram P G a a} {c : T → L.EdgeColour} {u v : Values L.cells T}
  {g : Geometry}

def cylinder {X : Type*} (Z : Type*) (S : Set X) : Set (X × Z) := {p | p.1 ∈ S}

theorem cylinder_card {X : Type*} (Z : Type*) (S : Set X) :
    Nat.card (cylinder Z S) = Nat.card S * Nat.card Z := by
  rw [← Nat.card_prod]
  exact Nat.card_congr {
    toFun := fun p => (⟨p.val.1, p.property⟩, p.val.2)
    invFun := fun p => ⟨(p.1.val, p.2), p.1.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

theorem Coloured.rectangle_balance (hc : L.Coloured c u v)
    (z : L.Edge → ℕ) (hz : ∀ i, incidentSum (fun s => s.val.1) z i =
      incidentSum (fun s => (L.edge s).val.1) z i)
    (A : T → Set V) (k : ℕ)
    (hA : ∀ t, Nat.card (A t) * k ^ z (c t).1 = Nat.card V)
    (r : P.Name) (i : L.Occurrence r) :
    Nat.card (rectangle A (L.sideRow u v r true i)) *
        Nat.card (Fin (P.input (r, false)).length → V) =
      Nat.card (rectangle A (L.sideRow u v r false i)) *
        Nat.card (Fin (P.input (r, true)).length → V) := by
  let d := fun t => z (c t).1
  have h₁ := rectangle_card A d k hA (L.sideRow u v r true i)
  have h₂ := rectangle_card A d k hA (L.sideRow u v r false i)
  have he : (∑ j, d (L.sideRow u v r true i j)) = ∑ j, d (L.sideRow u v r false i j) :=
    hc.side_balance z hz r i
  rw [he] at h₁
  rw [← h₁, ← h₂]
  ring

abbrev ruleSpace (V Z : Type*) (m : ℕ) := (Fin m → V) × Z

theorem Coloured.rule_table [Finite V] [Nonempty V] (hc : L.Coloured c u v)
    (hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ []) (h : IsReducedLoop g L)
    (z : L.Edge → ℕ) (hz : ∀ i, incidentSum (fun s => s.val.1) z i =
      incidentSum (fun s => (L.edge s).val.1) z i)
    (A : T → Set V) (ha : ∀ i j x, x ∈ A i → x ∈ A j → i = j)
    (k : ℕ) (hA : ∀ t, Nat.card (A t) * k ^ z (c t).1 = Nat.card V)
    (r : P.Name) (Z W : Type*) [Finite Z] [Finite W] [Nonempty W] {M j : ℕ} (hj : j < M) :
    let X := ruleSpace V Z (P.lhs r).length
    let Y := ruleSpace V W (P.rhs r).length
    let d := levelDimension (Nat.card X) (Nat.card Y) M
    ∃ e : X × Fin (d j) ≃ Y × Fin (d (j + 1)), ∀ (i : L.Occurrence r) p,
      (e p).1.1 ∈ rectangle A (L.sideRow u v r false i) ↔
        p.1.1 ∈ rectangle A (L.sideRow u v r true i) := by
  apply exists_level_equiv (fun i => cylinder Z (rectangle A (L.sideRow u v r true i)))
    (fun i => cylinder W (rectangle A (L.sideRow u v r false i)))
    (fun i j x => hc.disjoint hn h A ha r true i j x.1)
    (fun i j y => hc.disjoint hn h A ha r false i j y.1) Nat.card_pos _ hj
  intro i
  rw [cylinder_card, cylinder_card, Nat.card_prod, Nat.card_prod, mul_mul_mul_comm]
  rw [hc.rectangle_balance z hz A k hA r i]
  ring

end

end B0190.Statements.Diagram
