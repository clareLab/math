module

public import B0145.Statements.Main
public import Mathlib.Algebra.Module.ZMod
import Mathlib.Tactic.Abel

@[expose] public section

namespace B0145.FourFactors

open Statements

abbrev V := Bits4
abbrev W := Cube4

def lo (x : Fin 4) : Fin 2 := ⟨x.val % 2, by omega⟩
def hi (x : Fin 4) : Fin 2 := ⟨x.val / 2, by omega⟩
def digit (b : Fin 2) : Fin 4 := ⟨b.val, by omega⟩
def dbl (b : Fin 2) : Fin 4 := ⟨2 * b.val, by omega⟩

def low (x : W) : V := (lo x.1, lo x.2.1, lo x.2.2.1, lo x.2.2.2)
def high (x : W) : V := (hi x.1, hi x.2.1, hi x.2.2.1, hi x.2.2.2)
def lift (v : V) : W := (digit v.1, digit v.2.1, digit v.2.2.1, digit v.2.2.2)
def up (v : V) : W := (dbl v.1, dbl v.2.1, dbl v.2.2.1, dbl v.2.2.2)
def carry (u v : V) : V := (u.1 * v.1, u.2.1 * v.2.1, u.2.2.1 * v.2.2.1, u.2.2.2 * v.2.2.2)

theorem twice : ∀ u : V, u + u = 0 := by decide

theorem neg_eq_self (u : V) : -u = u := neg_eq_of_add_eq_zero_right (twice u)

theorem low_add (x y : W) : low (x + y) = low x + low y := by
  have one : ∀ a b : Fin 4, lo (a + b) = lo a + lo b := by decide
  exact Prod.ext (one _ _) (Prod.ext (one _ _) (Prod.ext (one _ _) (one _ _)))

theorem high_add (x y : W) : high (x + y) = high x + high y + carry (low x) (low y) := by
  have one : ∀ a b : Fin 4, hi (a + b) = hi a + hi b + lo a * lo b := by decide
  exact Prod.ext (one _ _) (Prod.ext (one _ _) (Prod.ext (one _ _) (one _ _)))

theorem double (x : W) : up (low x) = x + x := by
  have one : ∀ a : Fin 4, dbl (lo a) = a + a := by decide
  exact Prod.ext (one _) (Prod.ext (one _) (Prod.ext (one _) (one _)))

theorem low_up (v : V) : low (up v) = 0 := by
  have one : ∀ a : Fin 2, lo (dbl a) = 0 := by decide
  exact Prod.ext (one _) (Prod.ext (one _) (Prod.ext (one _) (one _)))

theorem high_add_up (x : W) (v : V) : high (x + up v) = high x + v := by
  have one : ∀ (a : Fin 4) (b : Fin 2), hi (a + dbl b) = hi a + b := by decide
  exact Prod.ext (one _ _) (Prod.ext (one _ _) (Prod.ext (one _ _) (one _ _)))

theorem low_lift_add_up (u v : V) : low (lift u + up v) = u := by
  have one : ∀ a b : Fin 2, lo (digit a + dbl b) = a := by decide
  exact Prod.ext (one _ _) (Prod.ext (one _ _) (Prod.ext (one _ _) (one _ _)))

theorem high_lift_add_up (u v : V) : high (lift u + up v) = v := by
  have one : ∀ a b : Fin 2, hi (digit a + dbl b) = b := by decide
  exact Prod.ext (one _ _) (Prod.ext (one _ _) (Prod.ext (one _ _) (one _ _)))

theorem lift_low_add_up_high (x : W) : lift (low x) + up (high x) = x := by
  have one : ∀ a : Fin 4, digit (lo a) + dbl (hi a) = a := by decide
  exact Prod.ext (one _) (Prod.ext (one _) (Prod.ext (one _) (one _)))

theorem up_add (u v : V) : up (u + v) = up u + up v := by
  have one : ∀ a b : Fin 2, dbl (a + b) = dbl a + dbl b := by decide
  exact Prod.ext (one _ _) (Prod.ext (one _ _) (Prod.ext (one _ _) (one _ _)))

theorem up_injective : Function.Injective up := by
  intro u v h
  have hu := high_add_up 0 u
  have hv := high_add_up 0 v
  rw [zero_add, h] at hu
  rw [zero_add] at hv
  rw [hu] at hv
  exact add_left_cancel hv

variable {E : Type} [AddCommGroup E]

def proj : W × E →+ V where
  toFun x := low x.1
  map_zero' := rfl
  map_add' x y := low_add x.1 y.1

def reduction (H : AddSubgroup (W × E)) : AddSubgroup V := H.map proj

theorem double_mem (exp : ∀ t : E, t + t = 0) {H : AddSubgroup (W × E)}
    {u : V} (hu : u ∈ reduction H) : (up u, (0 : E)) ∈ H := by
  obtain ⟨x, hx, rfl⟩ := hu
  change (up (low x.1), (0 : E)) ∈ H
  rw [double, ← exp x.2]
  exact H.add_mem hx hx

def defect (α : V → V) (u v : V) : V := carry u v + α (u + v) + α u + α v

def Compatible (α : V → V) (P : AddSubgroup V) : Prop := ∀ u ∈ P, ∀ v ∈ P, defect α u v ∈ P

def chartEquiv (E : Type) (α : V → V) : W × E ≃ (V × V) × E where
  toFun x := ((low x.1, high x.1 + α (low x.1)), x.2)
  invFun y := (lift y.1.1 + up (y.1.2 + α y.1.1), y.2)
  left_inv x := by
    ext1
    · change lift (low x.1) + up (high x.1 + α (low x.1) + α (low x.1)) = x.1
      rw [add_assoc, twice, add_zero, lift_low_add_up_high]
    · rfl
  right_inv y := by
    ext1
    · change (low (lift y.1.1 + up (y.1.2 + α y.1.1)),
        high (lift y.1.1 + up (y.1.2 + α y.1.1)) +
          α (low (lift y.1.1 + up (y.1.2 + α y.1.1)))) = y.1
      rw [low_lift_add_up, high_lift_add_up, add_assoc, twice, add_zero]
    · rfl

theorem chartEquiv_add (α : V → V) (x y : W × E) :
    chartEquiv E α (x + y + (up (defect α (low x.1) (low y.1)), 0)) =
      chartEquiv E α x + chartEquiv E α y := by
  have key : high (x.1 + y.1 + up (defect α (low x.1) (low y.1))) +
      α (low (x.1 + y.1 + up (defect α (low x.1) (low y.1)))) =
        high x.1 + α (low x.1) + (high y.1 + α (low y.1)) := by
    rw [high_add_up, high_add, low_add, low_add, low_up, add_zero, defect]
    have z : ∀ a b c d e f : V, a + b + c + (c + d + e + f) + d = a + e + (b + f) := by
      intro a b c d e f
      rw [show a + b + c + (c + d + e + f) + d = (a + e + (b + f)) + (c + c) + (d + d) by abel,
        twice, twice, add_zero, add_zero]
    exact z _ _ _ _ _ _
  ext1
  · ext1
    · change low (x.1 + y.1 + up _) = low x.1 + low y.1
      rw [low_add, low_add, low_up, add_zero]
    · exact key
  · change x.2 + y.2 + 0 = x.2 + y.2
    rw [add_zero]

theorem self_add_self (exp : ∀ t : E, t + t = 0) (z : (V × V) × E) : z + z = 0 :=
  Prod.ext (Prod.ext (twice _) (twice _)) (exp _)

def chartImage (exp : ∀ t : E, t + t = 0) (α : V → V) (zero : α 0 = 0)
    (H : AddSubgroup (W × E)) (comp : Compatible α (reduction H)) :
    AddSubgroup ((V × V) × E) where
  carrier := chartEquiv E α '' (H : Set (W × E))
  zero_mem' := by
    have z : high (0 : W) + α (low 0) = 0 := by
      rw [show low (0 : W) = 0 from rfl, zero]
      exact (add_zero _).trans rfl
    exact ⟨0, H.zero_mem, Prod.ext (Prod.ext rfl z) rfl⟩
  add_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    have dx : low x.1 ∈ reduction H := ⟨x, hx, rfl⟩
    have dy : low y.1 ∈ reduction H := ⟨y, hy, rfl⟩
    exact ⟨_, H.add_mem (H.add_mem hx hy) (double_mem exp (comp _ dx _ dy)),
      chartEquiv_add α x y⟩
  neg_mem' := by
    intro z hz
    rw [neg_eq_of_add_eq_zero_right (self_add_self exp z)]
    exact hz

theorem linearizable_of_compatible {I : Type} (exp : ∀ t : E, t + t = 0) (α : V → V)
    (zero : α 0 = 0) (H : I → AddSubgroup (W × E)) (comp : ∀ i, Compatible α (reduction (H i))) :
    GF2Linearizable4 H := by
  let inst : Module (ZMod 2) ((V × V) × E) :=
    AddCommGroup.zmodModule (fun z => by rw [two_smul]; exact self_add_self exp z)
  exact ⟨inst, chartEquiv E α,
    fun i => AddSubgroup.toZModSubmodule 2 (chartImage exp α zero (H i) (comp i)),
    fun i x => (chartEquiv E α).injective.mem_set_image⟩

end B0145.FourFactors
