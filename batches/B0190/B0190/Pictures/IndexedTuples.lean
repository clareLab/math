module

public import B0190.Pictures.ReadingSeparation
public import B0190.Pictures.UniformTables

@[expose] public section

namespace B0190.Statements.Diagram

noncomputable section

open scoped Classical

variable {V : Type} {m N : ℕ}

abbrev RemainingIndices (N m : ℕ) := Fin (m - 1) → Fin N

abbrev IndexedTuple (V : Type) (N m : ℕ) := ruleSpace V (RemainingIndices N m) m

def indexEquiv (N : ℕ) (h : 0 < m) :
    Fin N × RemainingIndices N m ≃ (Fin m → Fin N) :=
  Fintype.equivOfCardEq (by
    simp only [RemainingIndices, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel h])

def tupleEquiv (V : Type) (N : ℕ) (h : 0 < m) :
    Fin N × IndexedTuple V N m ≃ (Fin m → V × Fin N) where
  toFun p j := (p.2.1 j, indexEquiv N h (p.1, p.2.2) j)
  invFun x :=
    let y := (indexEquiv N h).symm fun j => (x j).2
    (y.1, (fun j => (x j).1), y.2)
  left_inv p := by simp
  right_inv x := by funext j; simp

def labelledTuple (N : ℕ) (h : 0 < m) (p : Fin m → Equiv.Perm V) :
    Fin N × IndexedTuple V N m ≃ (Fin m → V × Fin N) :=
  (tupleEquiv V N h).trans (Equiv.piCongrRight fun j =>
    Equiv.prodCongr (p j).symm (Equiv.refl _))

theorem labelledTuple_fst (h : 0 < m) (p : Fin m → Equiv.Perm V) (x : Fin N × IndexedTuple V N m)
    (j : Fin m) : (labelledTuple N h p x j).1 = (p j).symm (x.2.1 j) := rfl

private theorem fraction_of_subtype [Fintype V] {Y : Type} [Fintype Y] (P : V → Prop) (n : ℕ)
    (hn : Nat.card {x // P x} * n = Nat.card V) :
    (Finset.univ.filter fun p : V × Y => P p.1).card * n = Fintype.card (V × Y) := by
  apply card_product_fraction P n
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  exact hn

theorem indexed_card [Fintype V] (A : Fin m → Set V) (n : ℕ)
    (hn : Nat.card {x : Fin m → V // ∀ j, x j ∈ A j} * n = Nat.card (Fin m → V)) :
    (Finset.univ.filter fun x : Fin m → V × Fin N => ∀ j, (x j).1 ∈ A j).card * n =
      Fintype.card (Fin m → V × Fin N) := by
  let e : (Fin m → V × Fin N) ≃ (Fin m → V) × (Fin m → Fin N) := {
    toFun x := (fun j => (x j).1, fun j => (x j).2)
    invFun p j := (p.1 j, p.2 j)
    left_inv _ := rfl
    right_inv _ := rfl }
  rw [Fintype.card_congr e]
  refine Eq.trans ?_ (fraction_of_subtype (Y := Fin m → Fin N) (fun x => ∀ j, x j ∈ A j) n hn)
  congr 1
  apply Finset.card_equiv e
  intro x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

end

end B0190.Statements.Diagram
