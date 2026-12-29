module

public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Tactic.Ring

@[expose] public section

namespace B0180

open Finset Equiv

theorem card_fix_le {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : Finset Ω) :
    #{σ : Perm Ω | ∀ x ∈ S, σ x = x} ≤ (Fintype.card Ω - #S).factorial := by
  have h1 : #{σ : Perm Ω | ∀ x ∈ S, σ x = x} =
      Fintype.card {f : Perm Ω // ∀ a, ¬a ∉ S → f a = a} := by
    rw [Fintype.card_subtype]
    congr 1
    ext σ
    simp
  have h2 : Fintype.card {a : Ω // a ∉ S} = Fintype.card Ω - #S := by
    rw [Fintype.card_subtype]
    have : ({a : Ω | a ∉ S} : Finset Ω) = Sᶜ := by
      ext a
      simp
    rw [this, card_compl]
  rw [h1, ← Fintype.card_congr (Perm.subtypeEquivSubtypePerm (fun a : Ω => a ∉ S)),
    Fintype.card_perm, h2]

theorem card_agree_le {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (g : Perm Ω) (S : Finset Ω) :
    #{π : Perm Ω | ∀ x ∈ S, π x = g x} ≤ (Fintype.card Ω - #S).factorial := by
  refine le_trans ?_ (card_fix_le S)
  apply card_le_card_of_injOn (fun π => g⁻¹ * π)
  · intro π hπ
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hπ ⊢
    intro x hx
    rw [Perm.mul_apply, hπ x hx, Perm.inv_eq_iff_eq]
  · intro a _ b _ hab
    exact mul_left_cancel hab

theorem card_agree_mul_factorial_le {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (g : Perm Ω)
    (u : ℕ) : #{π : Perm Ω | u ≤ #{x | π x = g x}} * u.factorial ≤
      (Fintype.card Ω).factorial := by
  by_cases hu : u ≤ Fintype.card Ω
  · have hsub : ({π : Perm Ω | u ≤ #{x | π x = g x}} : Finset _) ⊆
        (powersetCard u (univ : Finset Ω)).biUnion
          (fun S => ({π : Perm Ω | ∀ x ∈ S, π x = g x} : Finset _)) := by
      intro π hπ
      simp only [mem_filter, mem_univ, true_and] at hπ
      obtain ⟨S, hS, hcard⟩ := exists_subset_card_eq hπ
      simp only [mem_biUnion, mem_powersetCard, mem_filter, mem_univ, true_and]
      refine ⟨S, ⟨subset_univ _, hcard⟩, fun x hx => ?_⟩
      have := hS hx
      simp only [mem_filter, mem_univ, true_and] at this
      exact this
    have hle : #{π : Perm Ω | u ≤ #{x | π x = g x}} ≤
        (Fintype.card Ω).choose u * (Fintype.card Ω - u).factorial := by
      calc #{π : Perm Ω | u ≤ #{x | π x = g x}}
          ≤ ∑ S ∈ powersetCard u (univ : Finset Ω), #{π : Perm Ω | ∀ x ∈ S, π x = g x} :=
            (card_le_card hsub).trans card_biUnion_le
        _ ≤ ∑ S ∈ powersetCard u (univ : Finset Ω), (Fintype.card Ω - u).factorial := by
            apply sum_le_sum
            intro S hS
            rw [mem_powersetCard] at hS
            have := card_agree_le g S
            rwa [hS.2] at this
        _ = (Fintype.card Ω).choose u * (Fintype.card Ω - u).factorial := by
            rw [sum_const, card_powersetCard, card_univ, smul_eq_mul]
    calc #{π : Perm Ω | u ≤ #{x | π x = g x}} * u.factorial
        ≤ (Fintype.card Ω).choose u * (Fintype.card Ω - u).factorial * u.factorial :=
          Nat.mul_le_mul_right _ hle
      _ = (Fintype.card Ω).factorial := by
          rw [mul_assoc, mul_comm (Fintype.card Ω - u).factorial, ← mul_assoc,
            Nat.choose_mul_factorial_mul_factorial hu]
  · have : ({π : Perm Ω | u ≤ #{x | π x = g x}} : Finset _) = ∅ := by
      apply filter_false_of_mem
      intro π _ h
      have := card_le_univ ({x | π x = g x} : Finset Ω)
      omega
    rw [this, card_empty, Nat.zero_mul]
    exact Nat.zero_le _

end B0180
