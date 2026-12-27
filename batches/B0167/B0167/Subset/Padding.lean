module

public import B0167.Subset.Radius
public import Mathlib.GroupTheory.Perm.Fin

@[expose] public section

namespace B0167

open Finset Real

noncomputable section

variable {n : ℕ}

def IsFirst (ρ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) (y : Fin n) : Prop :=
  y ∈ S ∧ ∀ y' ∈ S, ρ y ≤ ρ y'

instance (ρ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) (y : Fin n) :
    Decidable (IsFirst ρ S y) := by
  unfold IsFirst
  infer_instance

theorem isFirst_unique {ρ : Equiv.Perm (Fin n)} {S : Finset (Fin n)} {y y' : Fin n}
    (h : IsFirst ρ S y) (h' : IsFirst ρ S y') : y = y' :=
  ρ.injective (le_antisymm (h.2 y' h'.1) (h'.2 y h.1))

theorem exists_isFirst (ρ : Equiv.Perm (Fin n)) {S : Finset (Fin n)} (hS : S.Nonempty) :
    ∃ y, IsFirst ρ S y := by
  obtain ⟨y, hy, h⟩ := Finset.exists_min_image S ρ hS
  exact ⟨y, hy, h⟩

theorem isFirst_mul_swap {ρ : Equiv.Perm (Fin n)} {S : Finset (Fin n)} {y y' : Fin n}
    (hy' : y' ∈ S) (h : IsFirst ρ S y) : IsFirst (ρ * Equiv.swap y y') S y' := by
  refine ⟨hy', fun z hz => ?_⟩
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_right]
  by_cases hzy : z = y
  · subst hzy
    rw [Equiv.swap_apply_left]
    exact h.2 y' hy'
  by_cases hzy' : z = y'
  · subst hzy'
    rw [Equiv.swap_apply_right]
  · rw [Equiv.swap_apply_of_ne_of_ne hzy hzy']
    exact h.2 z hz

theorem card_isFirst_eq {S : Finset (Fin n)} {y y' : Fin n} (hy : y ∈ S) (hy' : y' ∈ S) :
    (univ.filter fun ρ : Equiv.Perm (Fin n) => IsFirst ρ S y).card =
      (univ.filter fun ρ : Equiv.Perm (Fin n) => IsFirst ρ S y').card := by
  refine Finset.card_bij (fun ρ _ => ρ * Equiv.swap y y') (fun ρ hρ => ?_) (fun ρ₁ _ ρ₂ _ h =>
    mul_right_cancel h) (fun ρ hρ => ?_)
  · exact mem_filter.2 ⟨mem_univ _, isFirst_mul_swap hy' (mem_filter.1 hρ).2⟩
  · refine ⟨ρ * Equiv.swap y' y, mem_filter.2 ⟨mem_univ _, ?_⟩, ?_⟩
    · exact isFirst_mul_swap hy (mem_filter.1 hρ).2
    · rw [mul_assoc, Equiv.swap_comm y' y, Equiv.swap_mul_self, mul_one]

theorem card_mul_card_isFirst {S : Finset (Fin n)} {y : Fin n} (hy : y ∈ S) :
    S.card * (univ.filter fun ρ : Equiv.Perm (Fin n) => IsFirst ρ S y).card =
      Fintype.card (Equiv.Perm (Fin n)) := by
  have hS : S.Nonempty := ⟨y, hy⟩
  have h1 : ∑ y' ∈ S, (univ.filter fun ρ : Equiv.Perm (Fin n) => IsFirst ρ S y').card =
      Fintype.card (Equiv.Perm (Fin n)) := by
    rw [← Finset.card_biUnion]
    · rw [← Finset.card_univ]
      congr 1
      ext ρ
      simp only [mem_biUnion, mem_filter, mem_univ, true_and, iff_true]
      obtain ⟨z, hz⟩ := exists_isFirst ρ hS
      exact ⟨z, hz.1, hz⟩
    · intro a _ b _ hab
      refine Finset.disjoint_left.2 fun ρ ha hb => hab ?_
      exact isFirst_unique (mem_filter.1 ha).2 (mem_filter.1 hb).2
  rw [← h1, Finset.sum_congr rfl fun y' hy' => card_isFirst_eq hy' hy, Finset.sum_const,
    smul_eq_mul]

theorem card_exists_isFirst_mem {S S' : Finset (Fin n)} (hS' : S' ⊆ S) (hS : S.Nonempty) :
    (S.card : ℝ) * (univ.filter fun ρ : Equiv.Perm (Fin n) => ∃ y ∈ S', IsFirst ρ S y).card =
      S'.card * Fintype.card (Equiv.Perm (Fin n)) := by
  obtain ⟨y₀, hy₀⟩ := hS
  have h1 : (univ.filter fun ρ : Equiv.Perm (Fin n) => ∃ y ∈ S', IsFirst ρ S y).card =
      ∑ y ∈ S', (univ.filter fun ρ : Equiv.Perm (Fin n) => IsFirst ρ S y).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext ρ
      simp only [mem_filter, mem_univ, true_and, mem_biUnion]
    · intro a _ b _ hab
      refine Finset.disjoint_left.2 fun ρ ha hb => hab ?_
      exact isFirst_unique (mem_filter.1 ha).2 (mem_filter.1 hb).2
  rw [h1, Finset.sum_congr rfl fun y hy => card_isFirst_eq (hS' hy) hy₀, Finset.sum_const,
    smul_eq_mul]
  have h2 := card_mul_card_isFirst (n := n) hy₀
  have h3 : (S.card : ℝ) * (univ.filter fun ρ : Equiv.Perm (Fin n) => IsFirst ρ S y₀).card =
      Fintype.card (Equiv.Perm (Fin n)) := by exact_mod_cast h2
  push_cast
  rw [← h3]
  ring

end

end B0167
