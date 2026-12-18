module

public import B0010.Graph.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.DeriveFintype

@[expose] public section

namespace B0010

def modulus (i : ℕ) : ℕ :=
  if i % 2 = 0 then 2 else 3

instance (i : ℕ) : NeZero (modulus i) :=
  ⟨by unfold modulus; split <;> decide⟩

instance (i : ℕ) : Fact (modulus i).Prime :=
  ⟨by unfold modulus; split; exacts [Nat.prime_two, Nat.prime_three]⟩

inductive NativeVar (t N : ℕ) where
  | flag (i : Fin (t + 1)) (v : Fin N)
  | edge (i : Fin t) (j : Fin N) (e : Fin (2 * N))
  deriving DecidableEq, Fintype

variable {t N : ℕ}

def Value : NativeVar t N → Type
  | .flag _ _ => Bool
  | .edge i _ _ => ZMod (modulus i.val)

instance (x : NativeVar t N) : Fintype (Value x) := by
  cases x <;> unfold Value <;> infer_instance

abbrev NativeAssignment (t N : ℕ) := (x : NativeVar t N) → Value x

def domainSize : NativeVar t N → ℕ
  | .flag _ _ => 2
  | .edge i _ _ => modulus i.val

def code : (x : NativeVar t N) → Value x → ℕ
  | .flag _ _, b => Bool.toNat b
  | .edge _ _ _, z => ZMod.val z

def flagValue (a : NativeAssignment t N) (i : Fin (t + 1)) (v : Fin N) : Bool :=
  a (.flag i v)

def flow (a : NativeAssignment t N) (i : Fin t) (j : Fin N) :
    Fin (2 * N) → ZMod (modulus i.val) :=
  fun e => a (.edge i j e)

def divergence {R : Type*} [AddCommGroup R] (G : TwoCycle N) (x : Fin (2 * N) → R)
    (v : Fin N) : R :=
  ∑ e, ((if edgeSrc e = v then x e else 0) - (if edgeDst G e = v then x e else 0))

abbrev Table (t N : ℕ) := Fin t × Fin N × Fin N

def tableScope (G : TwoCycle N) (τ : Table t N) : Finset (NativeVar t N) :=
  insert (.flag τ.1.castSucc τ.2.2)
    ((incident G τ.2.2).image (NativeVar.edge τ.1 τ.2.1) ∪
      if τ.2.2 = root G then {.flag τ.1.succ τ.2.1} else ∅)

def TableHolds (G : TwoCycle N) (τ : Table t N) (a : NativeAssignment t N) : Prop :=
  flagValue a τ.1.castSucc τ.2.2 = true →
    divergence G (flow a τ.1 τ.2.1) τ.2.2 =
      if τ.2.2 = root G then (if flagValue a τ.1.succ τ.2.1 = true then 0 else 1) else 0

def UnitsHold (G : TwoCycle N) (a : NativeAssignment t N) : Prop :=
  (∀ v, flagValue a 0 v = true) ∧ flagValue a (Fin.last t) (root G) = false

def rowCode (G : TwoCycle N) (τ : Table t N) (a : NativeAssignment t N) :
    NativeVar t N → ℕ :=
  fun x => if x ∈ tableScope G τ then code x (a x) else 0

noncomputable def rows (G : TwoCycle N) (τ : Table t N) : Finset (NativeVar t N → ℕ) := by
  classical
  exact (Finset.univ.filter (TableHolds G τ)).image (rowCode G τ)

def readEdges (D : Finset (NativeVar t N)) (i : Fin t) (j : Fin N) : Finset (Fin (2 * N)) :=
  Finset.univ.filter fun e => NativeVar.edge i j e ∈ D

def Real (G : TwoCycle N) (i : Fin t) (D : Finset (NativeVar t N))
    (a : NativeAssignment t N) : Prop :=
  ∃ j h : Fin N,
    (∀ ℓ : Fin (t + 1), ℓ.val ≤ i.val → ∀ v, flagValue a ℓ v = true) ∧
    flagValue a i.succ j = false ∧
    (∀ v, divergence G (flow a i j) v =
      (if v = root G then 1 else 0) - (if v = h then 1 else 0)) ∧
    h ∈ giantAfter G (readEdges D i j) ∧
    (i.val + 1 = t → j = root G) ∧
    (∀ τ : Table t N, τ ≠ (i, j, h) → TableHolds G τ a) ∧
    flagValue a (Fin.last t) (root G) = false

end B0010
