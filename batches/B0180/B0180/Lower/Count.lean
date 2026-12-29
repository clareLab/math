module

public import B0041.Statements.Main
public import Mathlib.GroupTheory.Perm.Support
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Prod

@[expose] public section

open B0041 B0041.Statements

namespace B0180

open Finset B0041.Statements Equiv

theorem two_le_card_ne {X : Type*} [Fintype X] [DecidableEq X] {π σ : Perm X} (h : π ≠ σ) :
    2 ≤ #{x | π x ≠ σ x} := by
  have hs : #{x | π x ≠ σ x} = #(σ⁻¹ * π).support := by
    congr 1
    ext x
    simp only [mem_filter, mem_univ, true_and, Perm.mem_support, Perm.mul_apply, ne_eq,
      Perm.inv_eq_iff_eq]
  have h1 := Perm.card_support_ne_one (σ⁻¹ * π)
  have h0 : #(σ⁻¹ * π).support ≠ 0 := by
    rw [Ne, Perm.card_support_eq_zero, inv_mul_eq_one]
    exact fun h' => h h'.symm
  omega

theorem changeCount_eq_sum_filter {X : Type*} [Fintype X] [DecidableEq X] {d : ℕ}
    (s t : Fin d → Perm X) : changeCount s t = ∑ i, #{x | s i x ≠ t i x} := by
  classical
  rw [changeCount, Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter,
    Fintype.sum_prod_type]
  simp only [card_filter]

theorem defectCount_eq_card {X : Type*} [Fintype X] [DecidableEq X] {d : ℕ}
    (s : Fin d → Perm X) :
    defectCount s = #{p : X × Fin d × Fin d |
      p.2.1 < p.2.2 ∧ s p.2.1 (s p.2.2 p.1) ≠ s p.2.2 (s p.2.1 p.1)} := by
  rw [defectCount, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem defectCount_le {X : Type*} [Fintype X] [DecidableEq X] {d : ℕ}
    (s : Fin d → Perm X) : defectCount s ≤ Fintype.card X * d.choose 2 := by
  rw [defectCount_eq_card]
  have h : ({p : X × Fin d × Fin d | p.2.1 < p.2.2} : Finset _) =
      univ ×ˢ {x ∈ (univ : Finset (Fin d)) ×ˢ (univ : Finset (Fin d)) | x.1 < x.2} := by
    ext p
    simp
  calc #{p : X × Fin d × Fin d | p.2.1 < p.2.2 ∧ s p.2.1 (s p.2.2 p.1) ≠ s p.2.2 (s p.2.1 p.1)}
      ≤ #({p : X × Fin d × Fin d | p.2.1 < p.2.2} : Finset _) :=
        card_le_card (fun p hp => by simp only [mem_filter] at hp ⊢; exact ⟨hp.1, hp.2.1⟩)
    _ = Fintype.card X * d.choose 2 := by
        rw [h, card_product, card_product_filter_lt, card_univ, card_univ, Fintype.card_fin]

end B0180
