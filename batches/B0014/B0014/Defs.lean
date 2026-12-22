module

public import B0014.Statements.Main
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

namespace B0014

open Finset Module Statements

variable {n b m : ℕ}

def mono (A : Finset (Fin n)) : BoolFun n := fun x => if ∀ i ∈ A, x i = true then 1 else 0

def degLE (n k : ℕ) : Submodule (ZMod 2) (BoolFun n) :=
  Submodule.span (ZMod 2) (mono '' {A | A.card ≤ k})

def binomSum (n k : ℕ) : ℕ := ∑ i ∈ range (k + 1), n.choose i

def monoKey (n : ℕ) (A : Finset (Fin n)) : ℕ := A.card * 2 ^ n + ∑ i ∈ A, 2 ^ (i : ℕ)

def NotInLowerSpan (K : Type) {V ι : Type} [Field K] [AddCommGroup V] [Module K V] (key : ι → ℕ)
    (v : ι → V) (i : ι) : Prop :=
  v i ∉ Submodule.span K (v '' {j | key j < key i})

def Sat (ax : Fin m → BoolFun n) (J : Finset (Fin m)) : Set (Point n) :=
  {x | ∀ i ∈ J, ax i x = 0}

def StandardOn (X : Set (Point n)) (A : Finset (Fin n)) : Prop :=
  NotInLowerSpan (ZMod 2) (monoKey n) (fun B : Finset (Fin n) => fun x : X => mono B x) A

open Classical in
noncomputable def normalOn (X : Set (Point n)) (f : BoolFun n) : BoolFun n :=
  if h : ∃ g : BoolFun n, (∀ A, anfCoeff g A ≠ 0 → StandardOn X A) ∧ ∀ x ∈ X, g x = f x
  then h.choose else 0

def vars (S : Scopes n b m) (J : Finset (Fin m)) : Finset (Fin n) := J.biUnion fun i => (S i).1

def boundary (S : Scopes n b m) (J : Finset (Fin m)) : Finset (Fin n) :=
  (vars S J).filter fun v => (J.filter fun i => v ∈ (S i).1).card = 1

def Connected (S : Scopes n b m) (J : Finset (Fin m)) : Prop :=
  J.Nonempty ∧ ∀ I ⊆ J, I.Nonempty → I ≠ J →
    ∃ i ∈ I, ∃ j ∈ J \ I, ((S i).1 ∩ (S j).1).Nonempty

def Expanding (S : Scopes n b m) (s : ℕ) (c : ℝ) : Prop :=
  ∀ J : Finset (Fin m), 1 ≤ J.card → J.card ≤ s → c * J.card ≤ (boundary S J).card

open Classical in
noncomputable def boundaryFamily (S : Scopes n b m) (s : ℕ) : Finset (Finset (Fin n)) :=
  ((univ : Finset (Finset (Fin m))).filter fun J => Connected S J ∧ J.card ≤ s).image
    (boundary S)

open Classical in
noncomputable def connectedCount (S : Scopes n b m) (j : ℕ) : ℕ :=
  ((univ : Finset (Finset (Fin m))).filter fun J => J.card = j ∧ Connected S J).card

def boundaryClosure (S : Scopes n b m) (s : ℕ) (A : Finset (Fin n)) : Finset (Fin m) :=
  ((univ : Finset (Finset (Fin m))).filter fun J => J.card ≤ s ∧ boundary S J ⊆ A).sup id

noncomputable def reduce (S : Scopes n b m) (σ : Signing n m) (s B : ℕ) (f : BoolFun n) :
    BoolFun n :=
  ∑ A ∈ (univ : Finset (Finset (Fin n))).filter (fun A => A.card ≤ B),
    anfCoeff f A • normalOn (Sat (axioms S σ) (boundaryClosure S s A)) (mono A)

noncomputable def restrictRank (v : BoolFun n) (j : ℕ) : ℕ :=
  finrank (ZMod 2) ((degLE n j).map (LinearMap.mulLeft (ZMod 2) v))

end B0014
