module

public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Logic.Relation
public import Mathlib.Data.Fintype.Card

@[expose] public section

namespace B0010

structure CycleUnion (N : ℕ) where
  next₂ : Equiv.Perm (Fin N)
  cyc₂ : next₂.IsCycle ∧ next₂.support = Finset.univ

variable {N : ℕ}

theorem CycleUnion.pos (G : CycleUnion N) : 0 < N := by
  obtain ⟨x, -⟩ := G.cyc₂.1
  exact x.pos

def root (G : CycleUnion N) : Fin N :=
  ⟨0, G.pos⟩

def edgeSrc (e : Fin (2 * N)) : Fin N :=
  if h : e.val < N then ⟨e.val, h⟩ else ⟨e.val - N, by omega⟩

def edgeDst (G : CycleUnion N) (e : Fin (2 * N)) : Fin N :=
  if e.val < N then finRotate N (edgeSrc e) else G.next₂ (edgeSrc e)

def incident (G : CycleUnion N) (v : Fin N) : Finset (Fin (2 * N)) :=
  Finset.univ.filter fun e => edgeSrc e = v ∨ edgeDst G e = v

def Adjacent (G : CycleUnion N) (D : Finset (Fin (2 * N))) (u v : Fin N) : Prop :=
  ∃ e, e ∉ D ∧ ((edgeSrc e = u ∧ edgeDst G e = v) ∨ (edgeSrc e = v ∧ edgeDst G e = u))

def Joined (G : CycleUnion N) (D : Finset (Fin (2 * N))) : Fin N → Fin N → Prop :=
  Relation.ReflTransGen (Adjacent G D)

theorem adjacent_symm {G : CycleUnion N} {D : Finset (Fin (2 * N))} {u v : Fin N}
    (h : Adjacent G D u v) : Adjacent G D v u := by
  obtain ⟨e, he, h⟩ := h
  exact ⟨e, he, h.symm⟩

theorem joined_symm {G : CycleUnion N} {D : Finset (Fin (2 * N))} {u v : Fin N}
    (h : Joined G D u v) : Joined G D v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (adjacent_symm hbc) ih

noncomputable def giantAfter (G : CycleUnion N) (D : Finset (Fin (2 * N))) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter fun v => N < 2 * (Finset.univ.filter (Joined G D v)).card

def IsComponent (G : CycleUnion N) (D : Finset (Fin (2 * N))) (X : Finset (Fin N)) : Prop :=
  X.Nonempty ∧ ∀ u ∈ X, ∀ v, v ∈ X ↔ Joined G D u v

def Robust (G : CycleUnion N) (B : ℕ) : Prop :=
  ∀ D : Finset (Fin (2 * N)), D.card ≤ B →
    2 * (giantAfter G D).card > N ∧ IsComponent G D (giantAfter G D)

end B0010
