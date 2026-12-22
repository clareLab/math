module

public import B0013.Game
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace B0013.Wide
open Statements Finset

class Numbered (A : Type) where
  size : Nat
  key : A ≃ Fin size

open Numbered

instance (m : Nat) : Numbered (Fin m) := ⟨m, Equiv.refl _⟩

instance {A B : Type} [Numbered A] [Numbered B] : Numbered (A × B) :=
  ⟨size A * size B, (Equiv.prodCongr key key).trans finProdFinEquiv⟩

instance {A B : Type} [Numbered A] [Numbered B] : Numbered (A ⊕ B) :=
  ⟨size A + size B, (Equiv.sumCongr key key).trans finSumFinEquiv⟩

instance {A : Type} [Numbered A] (n : Nat) : Numbered (Fin n → A) :=
  ⟨size A ^ n, (Equiv.arrowCongr (Equiv.refl (Fin n)) key).trans finFunctionFinEquiv⟩

def entries (A : Type) [Numbered A] : List A := (List.finRange (size A)).map key.symm

@[simp] theorem listed {A : Type} [Numbered A] (x : A) : x ∈ entries A := by
  exact List.mem_map.mpr ⟨key x, List.mem_finRange _, Equiv.symm_apply_apply _ x⟩

@[simp] theorem length_entries (A : Type) [Numbered A] : (entries A).length = size A := by
  simp [entries]

variable {A J : Type} [Numbered J]

abbrev Rows (A : Type) := List (List (A × Bool))

def each (J : Type) [Numbered J] (f : J → Rows A) := (entries J).flatMap f

def anyOf (J : Type) [Numbered J] (f : J → A × Bool) := (entries J).map f

def Sat (v : A → Bool) (R : Rows A) :=
  ∀ c ∈ R, ∃ l ∈ c, v l.1 = l.2

theorem sat_both (v : A → Bool) (R S : Rows A) : Sat v (R ++ S) ↔ Sat v R ∧ Sat v S := by
  simp only [Sat, List.mem_append]
  constructor
  · exact fun h => ⟨fun c m => h c (.inl m), fun c m => h c (.inr m)⟩
  exact fun h c m => m.elim (h.1 c) (h.2 c)

theorem sat_each (v : A → Bool) (f : J → Rows A) :
    Sat v (each J f) ↔ ∀ i, Sat v (f i) := by
  simp only [Sat, each, List.mem_flatMap, listed, true_and]
  constructor
  · exact fun h i c m => h _ ⟨i, m⟩
  exact fun h c ⟨i, m⟩ => h i c m

theorem sat_single (v : A → Bool) (c : List (A × Bool)) :
    Sat v [c] ↔ ∃ l ∈ c, v l.1 = l.2 := by simp [Sat]

structure SizeBound (d : Nat) (R : Rows A) (n : Nat) : Prop where
  width : ∀ c ∈ R, c.length ≤ d
  count : R.length ≤ n

variable {d n k : Nat} {R S : Rows A}

theorem SizeBound.and (a : SizeBound d R n) (b : SizeBound d S k) : SizeBound d (R ++ S) (n+k) :=
  ⟨fun c h => (List.mem_append.mp h).elim (a.width c) (b.width c),
    by rw [List.length_append]; exact Nat.add_le_add a.count b.count⟩

theorem SizeBound.loop {f : J → Rows A} (p : ∀ i, SizeBound d (f i) n) :
    SizeBound d (each J f) (size J * n) := by
  constructor
  · intro c hc
    obtain ⟨i, _, m⟩ := List.mem_flatMap.mp hc
    exact (p i).width c m
  have bound (ls : List J) : (ls.flatMap f).length ≤ ls.length*n := by
    induction ls with
    | nil => simp
    | cons i ls ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul, Nat.add_comm]
      exact Nat.add_le_add ih (p i).count
  simpa only [each, length_entries] using bound (entries J)

theorem SizeBound.row {c : List (A × Bool)} (p : c.length ≤ d) : SizeBound d [c] 1 :=
  ⟨by simpa, le_rfl⟩

end B0013.Wide
