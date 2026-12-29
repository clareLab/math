module

public import B0180.Algorithm.Slot
import Mathlib.Tactic.Linarith

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

variable {Q base : ℕ}

def mulPower (j k : ℕ) (u v e : Term) : Command :=
  .seq (.assign j u) (.loop k e (.assign j (.var j * v)))

theorem triple_mulPower {j k a b N : ℕ} {u v e : Term} {F : State → Prop} (hne : j ≠ k)
    (hj : VarStable F j) (hk : VarStable F k)
    (hu : ∀ σ, F σ → u.val Q base σ = a) (hv : ∀ σ, F σ → v.val Q base σ = b)
    (he : ∀ σ, F σ → e.val Q base σ = N) (hb : 1 ≤ b) (hQ : a * b ^ N ≤ Q) :
    Triple Q base (mulPower j k u v e) F (fun σ => F σ ∧ σ.arrays 1 j = (a * b ^ N : ℕ))
      (u.toExpression.length + e.toExpression.length + 50 + N * (100 + v.toExpression.length)) := by
  let I := fun m σ => F σ ∧ σ.arrays 1 j = (a * b ^ m : ℕ)
  have init : Triple Q base (.assign j u) F (I 0) (u.toExpression.length + 7) :=
    Triple.assign fun σ h => ⟨hj σ _ h, by rw [write_var_self, hu σ h, pow_zero, mul_one]⟩
  have step : ∀ m < N, Triple Q base (.assign j (.var j * v))
      (fun σ => ∃ τ, I m τ ∧ σ = τ.write 1 k m) (I (m + 1)) (50 + v.toExpression.length) := by
    intro m hm
    refine (Triple.assign fun σ h => ?_).mono (fun _ h => h) (fun _ h => h)
      (by simp only [Term.toExpression_mul, Term.toExpression_var,
        length_wrapExpression, Expression.length]; omega)
    obtain ⟨τ, ⟨hf, heq⟩, rfl⟩ := h
    have hf' := hk τ (m : ℤ) hf
    have hj' : (τ.write 1 k m).arrays 1 j = (a * b ^ m : ℕ) :=
      (write_var_ne hne _).trans heq
    refine ⟨hj _ _ hf', ?_⟩
    rw [write_var_self, pow_succ, ← Nat.mul_assoc]
    exact Term.val_mul_nat (Term.val_var_nat hj') (hv _ hf') (by
      rw [Nat.mul_assoc, ← pow_succ]
      exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb hm)).trans hQ)
  have loop := Triple.loop (k := k) (e := e) (P := I 0) (I := I)
    (fun σ h => by rw [he σ h.1, Int.toNat_natCast]) (fun _ h => h) step
  refine (init.seq loop).mono (fun _ h => h) (fun _ h => h) ?_
  have := Nat.mul_le_mul_left N
    (show 47 + (50 + v.toExpression.length) ≤ 100 + v.toExpression.length by omega)
  omega

def boxSizeCommand := mulPower 95 99 1 (radix (.var 90)) inputDim

theorem triple_boxSize {d R : ℕ} {F : State → Prop} (h95 : VarStable F 95)
    (h99 : VarStable F 99) (hd : ∀ σ, F σ → inputDim.val Q base σ = d)
    (hr : ∀ σ, F σ → σ.arrays 1 90 = R)
    (hR : 2 * R + 1 ≤ Q) (hQ : (2 * R + 1) ^ d ≤ Q) :
    Triple Q base boxSizeCommand F
      (fun σ => F σ ∧ σ.arrays 1 95 = ((2 * R + 1) ^ d : ℕ)) (100 + d * 200) := by
  have h := triple_mulPower (u := 1) (e := inputDim) (v := radix (.var 90)) (a := 1)
    (show 95 ≠ 99 by decide) h95 h99 (fun _ _ => Term.val_ofNat 1)
    (fun σ hf => val_radix (Term.val_var_nat (hr σ hf)) hR) hd
    (by omega) (by rwa [one_mul])
  rw [one_mul] at h
  exact h.mono (fun _ h => h) (fun _ h => h) (by
    simp only [inputDim, radix, Term.toExpression_input, Term.toExpression_add,
      Term.toExpression_mul, Term.toExpression_var, Term.toExpression_ofNat,
      Expression.length, length_systemCell, length_wrapExpression]
    omega)

end B0180.Ram
