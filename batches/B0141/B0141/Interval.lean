module

public import B0141.Statements.Main
public import Mathlib.NumberTheory.LSeries.WeakPNT
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0141
open Finset Nat Filter Statements
open scoped Classical
noncomputable section

variable {b K N X p i x : ℕ}

def value (b N i : ℕ) := (N+i)^2+b

theorem value_bounds (hb : b ≤ 3) (fit : 2*N ≤ X) (hi : i < N) :
    N^2 ≤ value b N i ∧ value b N i ≤ X^2 := by
  unfold value
  exact ⟨(Nat.pow_le_pow_left (Nat.le_add_right N i) 2).trans (Nat.le_add_right ..),
    by nlinarith [Nat.pow_le_pow_left (show N+i+1 ≤ X by omega) 2]⟩

def shiftedRoots (b K N p : ℕ) := (range p).filter fun i => K < p ∧ p ∣ value b N i

theorem shiftedRoots_subset (b K N p : ℕ) : shiftedRoots b K N p ⊆ range p := filter_subset ..

theorem mod_mem_shiftedRoots (hp : 0 < p) : i%p ∈ shiftedRoots b K N p ↔
    K < p ∧ p ∣ value b N i := by
  have eq : value b N (i%p) ≡ value b N i [MOD p] :=
    (((Nat.mod_modEq i p).add_left N).pow 2).add_right b
  rw [shiftedRoots, mem_filter, mem_range, eq.dvd_iff (dvd_refl _)]
  exact and_iff_right (Nat.mod_lt i hp)

def HasPrimeAbove (X v : ℕ) := ∃ p, p.Prime ∧ X < p ∧ p ∣ v

theorem newPrimeFactor_of (big : 2*x ≤ X) (h : HasPrimeAbove X (x^2+b)) :
    HasNewPrimeFactorAbove b X x := by
  obtain ⟨p, pr, gt, dv⟩ := h
  refine ⟨p, pr, gt, dv, ?_⟩
  intro y low old
  have d : p ∣ (x+y)*(x-y) := by
    rw [← Nat.sq_sub_sq]
    simpa only [Nat.add_sub_add_right] using Nat.dvd_sub dv old
  rcases pr.dvd_mul.mp d with a|a
  · have := Nat.le_of_dvd (by omega : 0 < x+y) a
    omega
  have := Nat.le_of_dvd (by omega : 0 < x-y) a
  omega

theorem card_le_dyadicCount (P : ℕ → Prop) (S : Finset ℕ) (ok : ∀ i ∈ S, i < N ∧ P (N+i)) :
    S.card ≤ dyadicCount P N := by
  unfold Statements.dyadicCount
  refine card_le_card_of_injOn (fun i => N+i) ?_ (fun _ _ _ _ => Nat.add_left_cancel)
  intro i hi
  have := (ok _ hi).1
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.le_add_right .., by change N+i < 2*N; omega⟩, (ok _ hi).2⟩

end
end B0141
