module

public import B0190.Pictures.Colouring
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

namespace B0190.Statements.Diagram

noncomputable section

variable {α V T : Type*} {n : ℕ}

def rectangle (A : T → Set V) (x : Fin n → T) : Set (Fin n → V) :=
  {y | ∀ i, y i ∈ A (x i)}

def rectangleEquiv (A : T → Set V) (x : Fin n → T) :
    rectangle A x ≃ (∀ i, A (x i)) where
  toFun y i := ⟨y.val i, y.property i⟩
  invFun y := ⟨fun i => (y i).val, fun i => (y i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem rectangle_unique (A : T → Set V) (ha : ∀ i j x, x ∈ A i → x ∈ A j → i = j)
    {x y : Fin n → T} {z : Fin n → V} (hx : z ∈ rectangle A x) (hy : z ∈ rectangle A y) :
    x = y := funext fun i => ha _ _ _ (hx i) (hy i)

theorem rectangle_card (A : T → Set V) (d : T → ℕ) (k : ℕ)
    (h : ∀ i, Nat.card (A i) * k ^ d i = Nat.card V) (x : Fin n → T) :
    Nat.card (rectangle A x) * k ^ (∑ i, d (x i)) = Nat.card (Fin n → V) := by
  rw [Nat.card_congr (rectangleEquiv A x), Nat.card_pi, Nat.card_pi,
    ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => h (x i)

theorem incidence_sum {f : Option (Fin n) → List α} {E : Type*} [Fintype E]
    (e : E ≃ Site f) (z : E → ℕ) (v : Fin n) :
    (∑ i : Fin (f (some v)).length, z (e.symm (Site.cell ⟨v, i⟩))) =
      incidentSum (fun s => (e s).val.1) z v := by
  classical
  unfold incidentSum
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun i _ => e.symm (Site.cell ⟨v, i⟩)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i _
    simp [Site.cell]
  · intro i _ j _ he
    exact Fin.ext (congrArg (fun p => p.val.2) (e.symm.injective he))
  · intro s hs
    have hh := (Finset.mem_filter.mp hs).2
    have hi : (e s).val.2 < (f (some v)).length := by
      rw [← hh]
      exact (e s).property
    refine ⟨⟨_, hi⟩, Finset.mem_univ _, ?_⟩
    apply e.symm_apply_eq.mpr
    exact Subtype.ext (Prod.ext hh.symm rfl)

variable {P : Presentation α} {G : α → Type*} [∀ x, Group (G x)]
  {a : List α} {L : Diagram P G a a} {g : Geometry}

theorem Coloured.disjoint {c : T → L.EdgeColour} {u v : Values L.cells T}
    (hc : L.Coloured c u v)
    (hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ []) (h : IsReducedLoop g L)
    (A : T → Set V) (ha : ∀ i j x, x ∈ A i → x ∈ A j → i = j)
    (r : P.Name) (b : Bool) (i j : L.Occurrence r) (y : Fin (P.input (r, b)).length → V)
    (hi : y ∈ rectangle A (L.sideRow u v r b i)) (hj : y ∈ rectangle A (L.sideRow u v r b j)) :
    i = j :=
  hc.injective hn h r b (rectangle_unique A ha hi hj)

end

end B0190.Statements.Diagram
