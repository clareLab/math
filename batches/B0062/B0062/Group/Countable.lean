module

public import B0062.Group.Ambient
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.SetTheory.Cardinal.Free

@[expose] public section

namespace B0062

open Statements

instance : Countable Z := QuotientAddGroup.countable

instance : Countable Heis := by
  have h : Function.Injective fun x : Heis => (x.v, x.t, x.z) := by
    intro a b hab
    simp only [Prod.mk.injEq] at hab
    exact Heis.ext hab.1 hab.2.1 hab.2.2
  exact h.countable

instance : Countable (Multiplicative ℤ) := Countable.of_equiv ℤ Multiplicative.ofAdd

instance : Countable U := SemidirectProduct.equivProd.injective.countable

instance : Countable V := SemidirectProduct.equivProd.injective.countable

theorem countable_GL (R : Type*) [Ring R] [Countable R] (n : ℕ) : Countable (GL (Fin n) R) := by
  have : Countable (Matrix (Fin n) (Fin n) R) := inferInstanceAs (Countable (Fin n → Fin n → R))
  exact Units.val_injective.countable

end B0062
