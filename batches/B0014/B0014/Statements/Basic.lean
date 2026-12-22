module

public import Mathlib.Data.ZMod.Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic

@[expose] public section

namespace B0014.Statements

open Finset

abbrev Point (n : ℕ) := Fin n → Bool

abbrev BoolFun (n : ℕ) := Point n → ZMod 2

def pointOf {n : ℕ} (s : Finset (Fin n)) : Point n := fun i => decide (i ∈ s)

def anfCoeff {n : ℕ} (f : BoolFun n) (s : Finset (Fin n)) : ZMod 2 :=
  ∑ t ∈ s.powerset, f (pointOf t)

def degree {n : ℕ} (f : BoolFun n) : ℕ :=
  ((univ : Finset (Finset (Fin n))).filter fun s => anfCoeff f s ≠ 0).sup card

def IsProduct {n : ℕ} (d : ℕ) (T : BoolFun n) : Prop :=
  ∃ gs : List (BoolFun n), (∀ g ∈ gs, degree g ≤ d) ∧ T = gs.prod

def productCount {n : ℕ} (products : Finset (BoolFun n)) : ℕ :=
  (products.filter fun T => T ≠ 0).card

def clauseAxiom {n : ℕ} (s : Finset (Fin n)) (w : Point n) : BoolFun n :=
  fun x => if ∀ v ∈ s, x v = w v then 1 else 0

abbrev Scopes (n b m : ℕ) := Fin m → {s : Finset (Fin n) // s.card = b}

abbrev Signing (n m : ℕ) := Fin m → Point n

def axioms {n b m : ℕ} (S : Scopes n b m) (σ : Signing n m) : Fin m → BoolFun n :=
  fun i => clauseAxiom (S i).1 (σ i)

def Unsatisfiable {n m : ℕ} (ax : Fin m → BoolFun n) : Prop :=
  ∀ x : Point n, ∃ i, ax i x ≠ 0

def Refutes {n m : ℕ} (ax : Fin m → BoolFun n) (arity clauses : ℕ)
    (Rep : BoolFun n → Prop) : Prop :=
  ∃ (len : ℕ) (L : Fin (len + 1) → BoolFun n), L (Fin.last len) = 1 ∧
    ∀ l, (∃ i, L l = ax i) ∨
      (Rep (L l) ∧ ∃ (P : Finset (Fin (len + 1))) (Q : Finset (Fin m)),
        P.card ≤ arity ∧ Q.card ≤ clauses ∧ (∀ p ∈ P, p < l) ∧
          ∀ x, (∀ p ∈ P, L p x = 0) → (∀ q ∈ Q, ax q x = 0) → L l x = 0)

def ScalarSpan {n : ℕ} (products : Finset (BoolFun n)) (f : BoolFun n) : Prop :=
  ∃ c : BoolFun n → ZMod 2, f = ∑ T ∈ products, c T • T

def CoefficientSpan {n : ℕ} (coeffDeg : ℕ) (products : Finset (BoolFun n)) (f : BoolFun n) :
    Prop :=
  ∃ H : BoolFun n → BoolFun n, (∀ T ∈ products, degree (H T) ≤ coeffDeg) ∧
    f = ∑ T ∈ products, H T * T

def ScalarSpanRefutation {n m : ℕ} (ax : Fin m → BoolFun n) (factorDeg : ℕ)
    (products : Finset (BoolFun n)) : Prop :=
  (∀ T ∈ products, IsProduct factorDeg T) ∧
    Refutes ax (arity := 2) (clauses := 0) (ScalarSpan products)

def CoefficientSpanRefutation {n m : ℕ} (ax : Fin m → BoolFun n)
    (arity clauses factorDeg coeffDeg : ℕ) (products : Finset (BoolFun n)) : Prop :=
  (∀ T ∈ products, IsProduct factorDeg T) ∧
    Refutes ax arity clauses (CoefficientSpan coeffDeg products)

end B0014.Statements
