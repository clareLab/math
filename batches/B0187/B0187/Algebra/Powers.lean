module

public import B0187.Algebra.Growth

@[expose] public section

namespace B0187

noncomputable section

open Module Submodule
open scoped Pointwise

variable {k A : Type*} [Field k] [Ring A] [Algebra k A] {U V Y : Submodule k A}

theorem pow_le_of_mul_eq_bot (h : U ≤ V ⊔ Y) (h1 : 1 ≤ V)
    (n : ℕ) (hz : Y * V ^ n * Y = ⊥) :
    U ^ n ≤ V ^ n ⊔ V ^ n * Y * V ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact le_sup_left
  | succ n ih =>
    have hv := pow_le_pow_right' h1 (Nat.le_succ n)
    have hz' : Y * V ^ n * Y = ⊥ :=
      bot_unique ((mul_le_mul' (mul_le_mul' le_rfl hv) le_rfl).trans hz.le)
    rw [pow_succ']
    refine (mul_le_mul' h (ih hz')).trans ?_
    change (V + Y) * (V ^ n + V ^ n * Y * V ^ n) ≤ _
    rw [add_mul, mul_add, mul_add, ← mul_assoc Y, ← mul_assoc Y, hz', bot_mul,
      show (⊥ : Submodule k A) = 0 from rfl, add_zero, ← mul_assoc V, ← mul_assoc V,
      ← pow_succ']
    refine sup_le (sup_le le_sup_left (le_sup_of_le_right (mul_le_mul' le_rfl hv)))
      (le_sup_of_le_right ?_)
    have hv1 : 1 ≤ V ^ (n + 1) := by simpa using pow_le_pow_right' h1 (Nat.zero_le (n + 1))
    exact mul_le_mul' (by simpa using mul_le_mul' hv1 (le_refl Y)) hv

theorem pow_finrank_le_of_mul_eq_bot (h : U ≤ V ⊔ Y) (h1 : 1 ≤ V) (hV : V.FG) (hY : Y.FG)
    (hy : finrank k Y ≤ 1) (n : ℕ) (hz : Y * V ^ n * Y = ⊥) :
    finrank k ↥(U ^ n) ≤ finrank k ↥(V ^ n) + finrank k ↥(V ^ n) ^ 2 := by
  have hn := hV.pow n
  have hp := (hn.mul hY).mul hn
  let : Module.Finite k ↥(V ^ n) := Module.Finite.iff_fg.mpr hn
  let : Module.Finite k ↥(V ^ n * Y * V ^ n) := Module.Finite.iff_fg.mpr hp
  refine (Submodule.finrank_mono (pow_le_of_mul_eq_bot h h1 n hz)).trans
    ((Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add_left ?_ _))
  rw [sq]
  refine (finrank_mul_le (hn.mul hY) hn).trans (Nat.mul_le_mul_right _ ?_)
  exact (finrank_mul_le hn hY).trans (by simpa using Nat.mul_le_mul_left (finrank k ↥(V ^ n)) hy)

theorem span_mul_span_eq_bot {s : Set A} {y : A} (n : ℕ)
    (hz : ∀ F ∈ s ^ n, y * F * y = 0) :
    span k {y} * span k s ^ n * span k {y} = ⊥ := by
  rw [span_pow, span_mul_span, span_mul_span]
  refine bot_unique (span_le.mpr ?_)
  rintro _ ⟨_, ⟨_, rfl, F, hF, rfl⟩, _, rfl, rfl⟩
  simpa using hz F hF

end

end B0187
