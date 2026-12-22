module

public import B0026.Families
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring

@[expose] public section

namespace B0026

open Finset

variable {I X : Type*} [Fintype I] [Fintype X] [DecidableEq I] [DecidableEq X] {d : ℕ}

def single (p : I → X) : I → Finset X := fun i => {p i}

omit [Fintype I] [Fintype X] [DecidableEq I] [DecidableEq X] in
theorem allNonempty_single (p : I → X) : AllNonempty (single p) := fun _ => singleton_nonempty _

omit [Fintype X] [DecidableEq I] [DecidableEq X] in
theorem bot_single (C : FamPartition I X d) (p : I → X) : C.bot (single p) = single p := by
  funext i
  exact (C.full_bot _ (allNonempty_single p) i).subset_singleton_iff.1
    (C.bot_le _ (allNonempty_single p) i)

omit [Fintype X] [DecidableEq I] [DecidableEq X] in
theorem mem_top_single (C : FamPartition I X d) (p : I → X) (i : I) : p i ∈ C.top (single p) i :=
  C.le_top _ (allNonempty_single p) i (mem_singleton_self _)

omit [Fintype X] in
theorem exclusive (C : FamPartition I X d) (p : I → X) (i : I) (x : X) (hx : x ≠ p i)
    (h₁ : x ∈ C.top (single p) i) (h₂ : p i ∈ C.top (single (Function.update p i x)) i) :
    False := by
  set q := Function.update p i x with hq
  have qi : q i = x := Function.update_self ..
  have qj (j : I) (hj : j ≠ i) : q j = p j := Function.update_of_ne hj ..
  let T : I → Finset X := fun j => insert (q j) {p j}
  have ep : C.bot T = single p := by
    have := (C.uniform (single p) T (allNonempty_single p) ?_ ?_).1
    · rw [this, bot_single]
    · rw [bot_single]
      intro j
      simp [single, T]
    · intro j y hy
      simp only [T, mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl
      · by_cases hj : j = i
        · subst hj
          rwa [qi]
        · rw [qj j hj]
          exact mem_top_single C p j
      · exact mem_top_single C p j
  have eq : C.bot T = single q := by
    have := (C.uniform (single q) T (allNonempty_single q) ?_ ?_).1
    · rw [this, bot_single]
    · rw [bot_single]
      intro j
      simp [single, T]
    · intro j y hy
      simp only [T, mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact mem_top_single C q j
      · by_cases hj : j = i
        · subst hj
          exact h₂
        · rw [← qj j hj]
          exact mem_top_single C q j
  have := congrFun (ep.symm.trans eq) i
  simp only [single, singleton_inj] at this
  exact hx (qi ▸ this.symm)

theorem row (C : FamPartition I X d) (i : I) :
    2 * ∑ p : I → X, (C.top (single p) i).card ≤
      Fintype.card (I → X) * (Fintype.card X + 1) := by
  let flip : (I → X) × X → (I → X) × X := fun z => (Function.update z.1 i z.2, z.1 i)
  have inv : Function.Involutive flip := by
    rintro ⟨p, x⟩
    simp [flip]
  let f : (I → X) × X → ℕ := fun z => if z.2 ∈ C.top (single z.1) i then 1 else 0
  let g : (I → X) × X → ℕ := fun z => if z.2 = z.1 i then 2 else 1
  have le (z : (I → X) × X) : f z + f (flip z) ≤ g z := by
    obtain ⟨p, x⟩ := z
    by_cases hx : x = p i
    · subst hx
      have : flip (p, p i) = (p, p i) := by simp [flip]
      rw [this]
      simp only [f, g, ite_true]
      split_ifs <;> omega
    · have := exclusive C p i x hx
      simp only [f, g, flip, hx, ite_false]
      split_ifs <;> simp_all
  have sum_f : ∑ z, f z = ∑ p : I → X, (C.top (single p) i).card := by
    rw [Fintype.sum_prod_type]
    simp [f]
  have sum_g : ∑ z, g z = Fintype.card (I → X) * (Fintype.card X + 1) := by
    rw [Fintype.sum_prod_type]
    have (p : I → X) : ∑ x, g (p, x) = Fintype.card X + 1 := by
      have e (x : X) : g (p, x) = 1 + if x = p i then 1 else 0 := by
        simp only [g]
        split_ifs <;> rfl
      simp [e, sum_add_distrib]
    simp [this]
  have flip_sum : ∑ z, f (flip z) = ∑ z, f z :=
    Equiv.sum_comp (Function.Involutive.toPerm flip inv) f
  calc 2 * ∑ p : I → X, (C.top (single p) i).card = ∑ z, f z + ∑ z, f (flip z) := by
        rw [flip_sum, sum_f]
        ring
    _ = ∑ z, (f z + f (flip z)) := sum_add_distrib.symm
    _ ≤ ∑ z, g z := sum_le_sum fun z _ => le z
    _ = _ := sum_g

theorem upper [Nonempty X] (C : FamPartition I X d) :
    2 * d ≤ Fintype.card I * (Fintype.card X + 1) := by
  have hN : 0 < Fintype.card (I → X) := Fintype.card_pos
  have h₂ : Fintype.card (I → X) * d ≤ ∑ p : I → X, ∑ i, (C.top (single p) i).card := by
    simpa [total] using sum_le_sum (s := (univ : Finset (I → X)))
      (fun p _ => C.le_size_top _ (allNonempty_single p))
  have h₃ : 2 * ∑ p : I → X, ∑ i, (C.top (single p) i).card ≤
      Fintype.card I * (Fintype.card (I → X) * (Fintype.card X + 1)) := by
    rw [sum_comm, mul_sum]
    calc ∑ i, 2 * ∑ p : I → X, (C.top (single p) i).card
        ≤ ∑ _i : I, Fintype.card (I → X) * (Fintype.card X + 1) := sum_le_sum fun i _ => row C i
      _ = _ := by simp
  apply Nat.le_of_mul_le_mul_left _ hN
  calc Fintype.card (I → X) * (2 * d) = 2 * (Fintype.card (I → X) * d) := by ring
    _ ≤ 2 * ∑ p : I → X, ∑ i, (C.top (single p) i).card := Nat.mul_le_mul_left 2 h₂
    _ ≤ _ := h₃
    _ = _ := by ring

end B0026
