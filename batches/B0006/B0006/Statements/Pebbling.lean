module

public import B0006.Statements.Resolution
public import Mathlib.Data.Finset.Powerset

@[expose] public section

namespace B0006.Statements

structure Graph where
  vertices : Finset Nat
  target : Nat
  parents : Nat → Finset Nat
  target_mem : target ∈ vertices
  parents_subset : ∀ v ∈ vertices, parents v ⊆ vertices
  loopless : ∀ v ∈ vertices, v ∉ parents v

inductive Play (g : Graph) (s : Nat) : Finset Nat → Finset Nat → Nat → Prop
  | start : Play g s ∅ ∅ 0
  | white {O B t v} (prev : Play g s O B t) (vertex : v ∈ g.vertices)
      (notMem : v ∉ O) (hspace : (insert v O).card ≤ s) :
      Play g s (insert v O) B (t + 1)
  | black {O B t v} (prev : Play g s O B t) (vertex : v ∈ g.vertices)
      (notMem : v ∉ O) (ready : g.parents v ⊆ O) (hspace : (insert v O).card ≤ s) :
      Play g s (insert v O) (insert v B) (t + 1)
  | removeWhite {O B t v} (prev : Play g s O B t) (there : v ∈ O) (white : v ∉ B)
      (ready : g.parents v ⊆ O) : Play g s (O.erase v) B (t + 1)
  | removeBlack {O B t v} (prev : Play g s O B t) (there : v ∈ B) :
      Play g s (O.erase v) (B.erase v) (t + 1)

def Complete (g : Graph) (s t : Nat) : Prop := Play g s {g.target} {g.target} t

def axiomAt (g : Graph) (v : Nat) : Clause :=
  insert (v, true) ((g.parents v).image fun i => (i, false))

def formula (g : Graph) : BlockCNF :=
  insert {(g.target, false)} (g.vertices.image (axiomAt g))

def bitSet (B : Blocks) (A : Clause) : Finset Nat := A.biUnion (fun l => B l.1)

def pattern (T : Finset Nat) : Assignment := fun i => decide (i ∈ T)

def exclude (V T : Finset Nat) : Clause := V.image fun i => (i, !pattern T i)

open scoped Classical in
noncomputable def expansion (B : Blocks) (read : BlockFunction) (A : Clause) : BlockCNF :=
  ((bitSet B A).powerset.filter fun T => ¬ Hit read (pattern T) A).image (exclude (bitSet B A))

noncomputable def xorSubstitute (F : BlockCNF) (B : Blocks) : BlockCNF :=
  F.biUnion (expansion B (xorRead B))

/-- R0020 Black-white pebbling from semantic k-DNF resolution: a semantic R(k) refutation in
  formula space s, with d axiom downloads and length l, of the (k+1)-bit XOR substitution of
  the pebbling formula of a graph yields a black-white pebbling of its target with at most
  2(1+k+k·2^(k+1))^(k-1)·s^k + 1 pebbles in fewer than min(4d, 4l) moves -/
def PebblingTransfer : Prop :=
  ∀ (k s d l : Nat) (g : Graph) (B : Blocks), 0 < k →
    (blocks (formula g) : Set Nat).PairwiseDisjoint B →
    (∀ i ∈ blocks (formula g), (B i).card = k + 1) →
    Refutes (xorSubstitute (formula g) B) k s Semantic d l →
    ∃ t, Complete g (2 * ((1 + k + k * 2 ^ (k + 1)) ^ (k - 1) * s ^ k) + 1) t ∧
      t + 1 ≤ 4 * d ∧ t + 1 ≤ 4 * l

end B0006.Statements
