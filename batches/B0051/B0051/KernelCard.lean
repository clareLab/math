module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Units.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace B0051
open Finset
noncomputable section

variable {R ι : Type} [CommRing R] [Fintype R] [DecidableEq R]

theorem card_vanishing (p : Fin 6 → Prop) [DecidablePred p] :
    Fintype.card {y : Fin 6 → R // ∀ i, p i → y i = 0} =
      Fintype.card R ^ Fintype.card {i // ¬ p i} := by
  rw [← Fintype.card_fun]
  refine Fintype.card_congr
    { toFun := fun y i => y.val i.val
      invFun := fun z => ⟨fun i => if h : p i then 0 else z ⟨i, h⟩, fun i h => by simp [h]⟩
      left_inv := fun y => Subtype.ext (funext fun i => ?_)
      right_inv := fun z => funext fun i => by simp [i.property] }
  by_cases h : p i
  · simp [h, y.property i h]
  · simp [h]

theorem card_upper (r : ℕ) (hr : r ≤ 6) : Fintype.card {i : Fin 6 // ¬ i.val < r} = 6 - r := by
  interval_cases r <;> decide

theorem card_lower (r : ℕ) (hr : r ≤ 6) : Fintype.card {i : Fin 6 // ¬ r ≤ i.val} = r := by
  interval_cases r <;> decide

omit [Fintype R] [DecidableEq R] in
theorem sum_comb (P : Fin 6 → Fin 6 → R) (a c : Fin 6 → R) :
    ∑ k, (∑ i, c i * P i k) * a k = ∑ i, c i * ∑ k, P i k * a k := by
  simp_rw [sum_mul, mul_assoc]
  rw [sum_comm]
  simp_rw [← mul_sum]

omit [Fintype R] [DecidableEq R] in
theorem sum_regroup (P : Fin 6 → Fin 6 → R) (A : ι → Fin 6 → R) (C : ι → Fin 6 → R)
    (cs : Finset ι) (c : Fin 6 → R) (i' : Fin 6) :
    ∑ j ∈ cs, (∑ k, (∑ i, c i * P i k) * A j k) * C j i' =
      ∑ i, c i * ∑ j ∈ cs, (∑ k, P i k * A j k) * C j i' := by
  have step (j : ι) : (∑ k, (∑ i, c i * P i k) * A j k) * C j i' =
      ∑ i, c i * ((∑ k, P i k * A j k) * C j i') := by
    rw [sum_comb, sum_mul]
    simp_rw [mul_assoc]
  rw [sum_congr rfl fun j _ => step j, sum_comm]
  simp_rw [← mul_sum]

theorem card_common_kernel (A : ι → Fin 6 → R) (cs : Finset ι) (r : ℕ) (hr : r ≤ 6)
    (P D : Fin 6 → Fin 6 → R) (C : ι → Fin 6 → R) (e : R) (he : IsUnit e)
    (hN : ∀ i : Fin 6, r ≤ i.val → ∀ j ∈ cs, ∑ k, P i k * A j k = 0)
    (hD : ∀ i i' : Fin 6, r ≤ i.val → r ≤ i'.val →
      ∑ k, P i k * D k i' = if i = i' then 1 else 0)
    (hC : ∀ i i' : Fin 6, i.val < r → i'.val < r →
      ∑ j ∈ cs, (∑ k, P i k * A j k) * C j i' = if i = i' then e else 0) :
    Fintype.card {m : Fin 6 → R // ∀ j ∈ cs, ∑ k, m k * A j k = 0} =
      Fintype.card R ^ (6 - r) := by
  let φ : {y : Fin 6 → R // ∀ i : Fin 6, i.val < r → y i = 0} →
      {m : Fin 6 → R // ∀ j ∈ cs, ∑ k, m k * A j k = 0} := fun y =>
    ⟨fun k => ∑ i, y.val i * P i k, fun j hj => by
      rw [sum_comb]
      refine sum_eq_zero fun i _ => ?_
      by_cases h : i.val < r
      · rw [y.property i h, zero_mul]
      · rw [hN i (not_lt.mp h) j hj, mul_zero]⟩
  have inj : Function.Injective φ := by
    intro y y' eq
    have val (y : {y : Fin 6 → R // ∀ i : Fin 6, i.val < r → y i = 0}) (i' : Fin 6)
        (hi' : r ≤ i'.val) : ∑ k, (φ y).val k * D k i' = y.val i' := by
      change ∑ k, (∑ i, y.val i * P i k) * D k i' = _
      rw [sum_comb, sum_eq_single i']
      · rw [hD i' i' hi' hi', ite_eq_left rfl, mul_one]
      · intro i _ ne
        by_cases h : i.val < r
        · rw [y.property i h, zero_mul]
        · rw [hD i i' (not_lt.mp h) hi', ite_eq_right ne, mul_zero]
      · simp
    apply Subtype.ext
    funext i'
    by_cases h : i'.val < r
    · rw [y.property i' h, y'.property i' h]
    · rw [← val y i' (not_lt.mp h), ← val y' i' (not_lt.mp h), eq]
  let f : (Fin 6 → R) → Fin 6 → R := fun m i' =>
    if i'.val < r then ∑ j ∈ cs, (∑ k, m k * A j k) * C j i' else 0
  have fadd (m n : Fin 6 → R) : f (m + n) = f m + f n := by
    funext i'
    simp only [f, Pi.add_apply]
    split
    · simp only [add_mul, sum_add_distrib]
    · rw [add_zero]
  let σ : {z : Fin 6 → R // ∀ i' : Fin 6, r ≤ i'.val → z i' = 0} → Fin 6 → R := fun z k =>
    ∑ i, (↑he.unit⁻¹ * z.val i) * P i k
  have section_eq (z : {z : Fin 6 → R // ∀ i' : Fin 6, r ≤ i'.val → z i' = 0}) :
      f (σ z) = z.val := by
    funext i'
    simp only [f, σ]
    split
    · next h =>
      rw [sum_regroup, sum_eq_single i']
      · rw [hC i' i' h h, ite_eq_left rfl, mul_right_comm, IsUnit.val_inv_mul, one_mul]
      · intro i _ ne
        by_cases hi : i.val < r
        · rw [hC i i' hi h, ite_eq_right ne, mul_zero]
        · rw [z.property i (not_lt.mp hi), mul_zero, zero_mul]
      · simp
    · next h => exact (z.property i' (not_lt.mp h)).symm
  have vanish (m : {m : Fin 6 → R // ∀ j ∈ cs, ∑ k, m k * A j k = 0}) : f m.val = 0 := by
    funext i'
    simp only [f, Pi.zero_apply]
    split
    · exact sum_eq_zero fun j hj => by rw [m.property j hj, zero_mul]
    · rfl
  let ψ : {m : Fin 6 → R // ∀ j ∈ cs, ∑ k, m k * A j k = 0} ×
      {z : Fin 6 → R // ∀ i' : Fin 6, r ≤ i'.val → z i' = 0} → Fin 6 → R :=
    fun p => p.1.val + σ p.2
  have inj' : Function.Injective ψ := by
    rintro ⟨m, z⟩ ⟨m', z'⟩ eq
    have hz : z = z' := by
      have := congrArg f eq
      simp only [ψ, fadd, vanish, section_eq, zero_add] at this
      exact Subtype.ext this
    subst hz
    simp only [ψ, add_left_inj] at eq
    rw [Subtype.ext eq]
  have low := Fintype.card_le_of_injective φ inj
  have high := Fintype.card_le_of_injective ψ inj'
  rw [card_vanishing, card_upper r hr] at low
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    show Fintype.card {z : Fin 6 → R // ∀ i' : Fin 6, r ≤ i'.val → z i' = 0} =
      Fintype.card R ^ r by rw [card_vanishing, card_lower r hr]] at high
  have split : Fintype.card R ^ 6 = Fintype.card R ^ (6 - r) * Fintype.card R ^ r := by
    rw [← pow_add, Nat.sub_add_cancel hr]
  rw [split] at high
  have pos : 0 < Fintype.card R ^ r := pow_pos Fintype.card_pos r
  exact le_antisymm (Nat.le_of_mul_le_mul_right high pos) low

end
end B0051
