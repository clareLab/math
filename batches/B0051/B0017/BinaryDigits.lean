module

public import B0017.Statements.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Abel

@[expose] public section

namespace B0017.Z4Cube
open B0017.Statements
open Finset
noncomputable section

abbrev V := Bits3
abbrev W := Cube

def lo (x : Fin 4) : Fin 2 := ⟨x.val%2, by omega⟩
def hi (x : Fin 4) : Fin 2 := ⟨x.val/2, by omega⟩
def low (x : W) : V := (lo x.1, lo x.2.1, lo x.2.2)
def high (x : W) : V := (hi x.1, hi x.2.1, hi x.2.2)

def up (x : V) : W :=
  (⟨2*x.1.val, by omega⟩, ⟨2*x.2.1.val, by omega⟩, ⟨2*x.2.2.val, by omega⟩)

def carry (u v : V) : V := (u.1*v.1, u.2.1*v.2.1, u.2.2*v.2.2)

def idx (v : V) : Fin 8 := ⟨v.1.val+2*v.2.1.val+4*v.2.2.val, by omega⟩

def vec (i : Fin 8) : V :=
  (⟨i.val%2, by omega⟩, ⟨i.val/2%2, by omega⟩, ⟨i.val/4, by omega⟩)

def normal (i : Fin 7) := vec i.succ

def ortho (i : Fin 7) (x : V) : Prop :=
  let v := normal i
  v.1*x.1 + v.2.1*x.2.1 + v.2.2*x.2.2 = 0

instance (i : Fin 7) (x : V) : Decidable (ortho i x) := by unfold ortho; infer_instance

def plane (i : Fin 7) : Set V := {x | ortho i x}

def carryCochain (i : Fin 7) (u : V) : V := vec
  (![![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 2, 0, 0], ![0, 0, 0, 0, 0, 0, 2, 2],
     ![0, 0, 0, 4, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 2, 3], ![0, 0, 0, 0, 0, 0, 2, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0]] i (idx u))

def carryCocycle (i : Fin 7) (u v : V) :=
  carry u v + carryCochain i (u+v) + carryCochain i u + carryCochain i v

theorem twice : ∀ u : V, u+u = 0 := by decide +kernel
theorem double : ∀ x : W, up (low x) = x+x := by decide +kernel

theorem distinct : Function.Injective plane := by
  have h : ∀ i j : Fin 7, (∀ u, ortho i u ↔ ortho j u) → i = j := by decide +kernel
  exact fun i j eq => h i j fun u => Set.ext_iff.mp eq u

theorem low_add (x y : W) : low (x+y) = low x + low y := by
  have one : ∀ u v, lo (u+v) = lo u + lo v := by decide +kernel
  exact Prod.ext (one _ _) (Prod.ext (one _ _) (one _ _))

theorem high_add (x y : W) : high (x+y) = high x + high y + carry (low x) (low y) := by
  have one : ∀ u v, hi (u+v) = hi u + hi v + lo u * lo v := by decide +kernel
  exact Prod.ext (one _ _) (Prod.ext (one _ _) (one _ _))

theorem high_up : ∀ x : W, ∀ v, high (x+up v) = high x + v := by decide +kernel
theorem low_up : ∀ v, low (up v) = 0 := by decide +kernel

def digitEquiv (i : Fin 7) (x : W) : V × V := (low x, high x + carryCochain i (low x))

theorem digitEquiv_bijective (i : Fin 7) : Function.Bijective (digitEquiv i) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, by decide +kernel⟩
  have one : ∀ u v, lo u = lo v → hi u = hi v → u = v := by decide +kernel
  have split : ∀ x y : W, low x = low y → high x = high y → x = y := by
    intro x y he hh
    simp only [low, high, Prod.mk.injEq] at he hh
    exact Prod.ext (one _ _ he.1 hh.1)
      (Prod.ext (one _ _ he.2.1 hh.2.1) (one _ _ he.2.2 hh.2.2))
  intro x y he
  have h := congrArg Prod.snd he
  have e : low x = low y := congrArg Prod.fst he
  simp only [digitEquiv, e, add_left_inj] at h
  exact split _ _ e h

theorem digitEquiv_add (i : Fin 7) (x y : W) :
    digitEquiv i (x+y+up (carryCocycle i (low x) (low y))) = digitEquiv i x + digitEquiv i y := by
  unfold digitEquiv
  rw [high_up, high_add]
  simp only [low_add, low_up, add_zero, Prod.mk_add_mk, carryCocycle]
  have zero : ∀ a b c d e f : V, a+b+c+(c+d+e+f)+d = a+e+(b+f) := by
    intro a b c d e f
    rw [show a+b+c+(c+d+e+f)+d = (a+e+(b+f))+(c+c)+(d+d) by abel,
      twice, twice, add_zero, add_zero]
  rw [zero]

def InPair (u v x : V) := x = 0 ∨ x = u ∨ x = v ∨ x = u+v
instance (u v x : V) : Decidable (InPair u v x) := by unfold InPair; infer_instance

theorem carryCocycle_plane : ∀ i u v, ¬ InPair u v (carryCocycle i u v) →
    ∀ x, (ortho i x ↔ InPair u v x) ∧ (¬ ortho i x → InPair u v (x+carryCocycle i u v)) := by
  decide +kernel

end
end B0017.Z4Cube
