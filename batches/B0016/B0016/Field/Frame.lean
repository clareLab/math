module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

namespace B0016

open Finset

section Frame

variable {K ι : Type} [Field K]

def lineK (e : ι → K) (t : K) (A B : ι → K) : ι → K :=
  fun l => A l + t * (B l + e l)

def lineSlope (e : ι → K) (t u : K) (X Y : ι → K) : ι → K :=
  fun l => (X l - Y l) / (t - u) - e l

def lineBase (t u : K) (X Y : ι → K) : ι → K :=
  fun l => X l - t * ((X l - Y l) / (t - u))

def twoPoints (e : ι → K) (t u : K) (htu : t ≠ u) :
    ((ι → K) × (ι → K)) ≃ ((ι → K) × (ι → K)) where
  toFun p := (lineK e t p.1 p.2, lineK e u p.1 p.2)
  invFun p := (lineBase t u p.1 p.2, lineSlope e t u p.1 p.2)
  left_inv := by
    rintro ⟨A, B⟩
    have hn := sub_ne_zero.mpr htu
    apply Prod.ext <;> funext l <;> simp only [lineK, lineBase, lineSlope] <;> field_simp <;> ring
  right_inv := by
    rintro ⟨X, Y⟩
    have hn := sub_ne_zero.mpr htu
    apply Prod.ext <;> funext l <;> simp only [lineK, lineBase, lineSlope] <;> field_simp <;> ring

def unitK [DecidableEq ι] (i : ι) : ι → K := fun l => if l = i then 1 else 0

def pointK [DecidableEq ι] (A₀ A₁ : ι → K) (i : ι) (t : K) : ι → K :=
  lineK (unitK i) t A₀ A₁

def bitK (b : Bool) : K := if b then 1 else 0

def tagK [Fintype ι] (z : ι → K) (x : ι → Bool) : K := ∑ l, z l * bitK (x l)

theorem bitK_not_sub_ne (b : Bool) : bitK (!b) - bitK b ≠ (0 : K) := by
  cases b <;> simp [bitK]

theorem correct [Fintype ι] [DecidableEq ι] (x : ι → Bool) (A₀ A₁ : ι → K) (i : ι) (t : K) :
    tagK (pointK A₀ A₁ i t) x = tagK A₀ x + t * (tagK A₁ x + bitK (x i)) := by
  unfold tagK pointK lineK unitK
  simp only [add_mul, mul_assoc, sum_add_distrib, ← mul_sum]
  simp

end Frame

end B0016
