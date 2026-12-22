module

public import B0005.Statements.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace B0005

open Statements

theorem exists_signed_kernel_vector {β : Type} [Fintype β] (rows : β → Finset Literal)
    (V : Finset Nat) (small : Fintype.card β < V.card) :
    ∃ w : Nat → ℚ, (∀ i, i ∉ V → w i = 0) ∧ (∃ i ∈ V, w i ≠ 0) ∧
      ∀ b, (∃ l ∈ rows b, w l.1 ≠ 0) →
        ∃ m ∈ rows b, w m.1 ≠ 0 ∧ decide (0 < w m.1) = m.2 := by
  let coord (i : Nat) : (V → ℚ) →ₗ[ℚ] ℚ :=
    if h : i ∈ V then LinearMap.proj (φ := fun _ : V => ℚ) ⟨i,h⟩ else 0
  let term (l : Literal) := if l.2 then coord l.1 else -coord l.1
  let A : (V → ℚ) →ₗ[ℚ] (β → ℚ) := LinearMap.pi fun b => ∑ l ∈ rows b, term l
  have singular : ¬ Function.Injective A := by
    intro inj
    apply small.not_ge
    simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] using
      LinearMap.finrank_le_finrank_of_injective inj
  obtain ⟨x, y, eq, ne⟩ := Function.not_injective_iff.mp singular
  let v := x - y
  have ker : A v = 0 := by rw [show v = x - y from rfl, map_sub, eq, sub_self]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (show v ≠ 0 from sub_ne_zero.mpr ne)
  refine ⟨fun j => coord j v, fun j hj => by simp [coord, hj], ⟨i, i.property, ?_⟩, ?_⟩
  · simpa [coord] using hi
  · rintro b ⟨l, hl, nz⟩
    have row : ∑ m ∈ rows b, term m v = 0 := by
      simpa only [A, LinearMap.pi_apply, LinearMap.sum_apply, Pi.zero_apply] using congrFun ker b
    have touched : term l v ≠ 0 := by cases pol : l.2 <;> simp [term, pol, nz]
    obtain ⟨m, hm, pos⟩ := Finset.exists_pos_of_sum_zero_of_exists_nonzero
      (fun m => term m v) row ⟨l, hl, touched⟩
    refine ⟨m, hm, ?_⟩
    cases pol : m.2 <;> simp [term, pol] at pos ⊢ <;> grind

end B0005
