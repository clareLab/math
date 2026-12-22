module

public import B0045.Statements.Main
import Mathlib.GroupTheory.Index
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0045

open Statements Finset

variable {J Γ B : Type} [AddCommGroup Γ] [AddCommGroup B]

theorem card_sup_mul_card_inf (U V : AddSubgroup Γ) :
    Nat.card ↥(U ⊔ V) * Nat.card ↥(U ⊓ V) = Nat.card U * Nat.card V := by
  have h1 := AddSubgroup.relIndex_mul_card (H := V) (K := U ⊔ V)
  have h2 := AddSubgroup.relIndex_mul_card (H := V) (K := U)
  rw [AddSubgroup.relIndex_sup_right, inf_eq_left.mpr le_sup_right] at h1
  rw [← h1, ← h2, inf_comm]
  ring

theorem profile_of_eq_bot {H : J → AddSubgroup Γ} {T : Finset J} (h : T.inf H = ⊥) :
    profile 2 H T = Real.log (Nat.card Γ) / Real.log 2 := by
  rw [profile, h, AddSubgroup.card_bot, Nat.cast_one, Real.log_one, sub_zero, Nat.cast_ofNat]

variable [DecidableEq J]

theorem profile_sup_sub_of_le {H : J → AddSubgroup Γ} {j : J} {T : Finset J}
    (h : T.inf H ≤ H j) : profile 2 H ({j} ⊔ T) - profile 2 H T = 0 := by
  rw [profile, profile, Finset.inf_union, Finset.inf_singleton, inf_eq_right.mpr h, sub_self]

variable [Finite Γ] [Finite B]

theorem profile_sup_sub {H : J → AddSubgroup Γ} {j : J} {φ : Γ →+ B} (hj : H j = φ.ker)
    (T : Finset J) :
    profile 2 H ({j} ⊔ T) - profile 2 H T =
      Real.log (Nat.card ((T.inf H).map φ)) / Real.log 2 := by
  have hc : Nat.card ((T.inf H).map φ) * Nat.card ↥(φ.ker ⊓ T.inf H) = Nat.card ↥(T.inf H) := by
    rw [← AddSubgroup.relIndex_ker, AddSubgroup.relIndex_mul_card]
  have h1 : (0 : ℝ) < Nat.card ((T.inf H).map φ) := by exact_mod_cast Nat.card_pos
  have h2 : (0 : ℝ) < Nat.card ↥(φ.ker ⊓ T.inf H) := by exact_mod_cast Nat.card_pos
  rw [profile, profile, Finset.inf_union, Finset.inf_singleton, hj, ← hc, Nat.cast_mul,
    Real.log_mul h1.ne' h2.ne', Nat.cast_ofNat]
  ring

theorem profile_singleton {H : J → AddSubgroup Γ} {j : J} {φ : Γ →+ B} (hj : H j = φ.ker) :
    profile 2 H {j} = Real.log (Nat.card ((⊤ : AddSubgroup Γ).map φ)) / Real.log 2 := by
  have h := profile_sup_sub hj ∅
  rw [Finset.inf_empty] at h
  have h0 : profile 2 H ∅ = 0 := by
    rw [profile, Finset.inf_empty, AddSubgroup.card_top, sub_self, zero_div]
  rw [← h, h0, sub_zero]
  simp

theorem profile_add_sub_of_map_eq_top {H : J → AddSubgroup Γ} {j : J} {φ : Γ →+ B}
    (hj : H j = φ.ker) {T : Finset J} (h : (T.inf H).map φ = ⊤) :
    profile 2 H {j} + profile 2 H T - profile 2 H ({j} ⊔ T) = 0 := by
  have e1 := profile_singleton hj
  have e2 := profile_sup_sub hj T
  rw [h] at e2
  rw [eq_top_iff.mpr (h.symm.le.trans (AddSubgroup.map_mono le_top))] at e1
  linarith

end B0045
