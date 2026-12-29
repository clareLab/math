module

public import B0180.Algorithm.Slot
import Mathlib.Tactic.Linarith

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

variable {d Q base R : ℕ}

def indexTerm (a : ℕ) (radius : Term) : Term :=
  .var 101 * radix radius + (.get a (inputDim - 1 - .var 102) + radius)

def indexCommand (a : ℕ) (radius : Term) : Command :=
  .seq (.assign 101 0) (.loop 102 inputDim (.assign 101 (indexTerm a radius)))

theorem index_digit {j i b : ℕ} (hi : i < d) :
    j / b ^ (d - i) * b + j / b ^ (d - (i + 1)) % b = j / b ^ (d - (i + 1)) := by
  rw [show d - i = d - (i + 1) + 1 by omega, pow_succ, ← Nat.div_div_eq_div_mul,
    Nat.mul_comm, Nat.div_add_mod]

theorem val_indexTerm {a i j : ℕ} {u : Term} {σ : State}
    (hu : u.val Q base σ = R) (hd : inputDim.val Q base σ = d)
    (hi : i < d) (hj : j < (2 * R + 1) ^ d)
    (h101 : σ.arrays 1 101 = ((j / (2 * R + 1) ^ (d - i) : ℕ) : ℤ))
    (h102 : σ.arrays 1 102 = i) (hs : Slot d a (boxVec R j) σ)
    (hdQ : d < Q) (hR : 2 * R + 1 ≤ Q) (hQ : (2 * R + 1) ^ d ≤ Q) :
    (indexTerm a u).val Q base σ = ((j / (2 * R + 1) ^ (d - (i + 1)) : ℕ) : ℤ) := by
  let t := d - (i + 1)
  let b := 2 * R + 1
  have ht : t < d := by unfold t; omega
  have et : (inputDim - 1 - Term.var 102).val Q base σ = t := by
    have e := Term.val_sub_nat (Term.val_sub_nat hd (Term.val_ofNat 1) (by omega) hdQ.le)
      (Term.val_var_nat h102) (by omega) (by omega)
    rw [e, show d - 1 - i = t by unfold t; omega]
  have eg := (Term.val_get_nat a et (ht.trans hdQ)).trans (hs ⟨t, ht⟩)
  have he : (Term.get a (inputDim - 1 - .var 102) + u).val Q base σ =
      ((j / b ^ t % b : ℕ) : ℤ) := by
    rw [Term.val_add, eg, hu]
    change wrap Q (((j / b ^ t % b : ℕ) : ℤ) - R + R) = _
    rw [sub_add_cancel, wrap_nat ((Nat.mod_lt _ (show b > 0 by unfold b; omega)).le.trans hR)]
  have heq : j / b ^ (d - i) * b + j / b ^ t % b = j / b ^ t := index_digit hi
  have hle : j / b ^ t ≤ Q := (Nat.div_le_self _ _).trans (hj.le.trans hQ)
  have hmul : j / (2 * R + 1) ^ (d - i) * (2 * R + 1) ≤ Q := by
    change j / b ^ (d - i) * b ≤ Q
    omega
  unfold indexTerm
  rw [Term.val_add_nat (Term.val_mul_nat (Term.val_var_nat h101) (val_radix hu hR) hmul) he
    (by change j / b ^ (d - i) * b + j / b ^ t % b ≤ Q; omega)]
  exact congrArg Nat.cast heq

theorem triple_index {F : State → Prop} {a : ℕ} {u : Term} {w : Fin d → ℤ}
    (h101 : VarStable F 101) (h102 : VarStable F 102)
    (hd : ∀ σ, F σ → inputDim.val Q base σ = d) (hu : ∀ σ, F σ → u.val Q base σ = R)
    (hs : ∀ σ, F σ → Slot d a w σ) (hw : nrm w ≤ R)
    (hdQ : d < Q) (hR : 2 * R + 1 ≤ Q) (hQ : (2 * R + 1) ^ d ≤ Q) :
    Triple Q base (indexCommand a u) F
      (fun σ => F σ ∧ ∃ j < (2 * R + 1) ^ d, boxVec R j = w ∧ σ.arrays 1 101 = j)
      (100 + d * (400 + 2 * u.toExpression.length)) := by
  obtain ⟨j, hj, rfl⟩ := exists_boxVec (mem_box.2 hw)
  let I := fun i σ => F σ ∧ σ.arrays 1 101 = ((j / (2 * R + 1) ^ (d - i) : ℕ) : ℤ)
  have init : Triple Q base (.assign 101 0) F (I 0) 8 := by
    refine Triple.assign fun σ h => ⟨h101 σ _ h, ?_⟩
    rw [write_var_self, Nat.sub_zero, Nat.div_eq_of_lt hj]
    rfl
  have step : ∀ i < d, Triple Q base (.assign 101 (indexTerm a u))
      (fun σ => ∃ τ, I i τ ∧ σ = τ.write 1 102 i) (I (i + 1))
      (350 + 2 * u.toExpression.length) := by
    intro i hi
    refine (Triple.assign fun σ h => ?_).mono (fun _ h => h) (fun _ h => h) (by
      simp only [indexTerm, inputDim, radix, Term.toExpression_mul, Term.toExpression_add,
        Term.toExpression_sub, Term.toExpression_get, Term.toExpression_input,
        Term.toExpression_var, Term.toExpression_ofNat, Expression.length,
        length_systemCell, length_wrapExpression]
      omega)
    obtain ⟨τ, ⟨hf, he⟩, rfl⟩ := h
    have hf' := h102 τ (i : ℤ) hf
    refine ⟨h101 _ _ hf', ?_⟩
    rw [write_var_self]
    exact val_indexTerm (hu _ hf') (hd _ hf') hi hj ((write_var_ne (by decide) _).trans he)
      (write_var_self _ _ _) (hs _ hf') hdQ hR hQ
  have loop := Triple.loop (k := 102) (e := inputDim) (P := I 0) (I := I)
    (fun σ h => by rw [hd σ h.1, Int.toNat_natCast]) (fun _ h => h) step
  refine (init.seq loop).mono (fun _ h => h) (fun σ h => ⟨h.1, j, hj, rfl, ?_⟩) ?_
  · rw [h.2, Nat.sub_self, pow_zero, Nat.div_one]
  · simp only [inputDim, Term.toExpression_input, Term.toExpression_ofNat, Expression.length,
      length_systemCell]
    have := Nat.mul_le_mul_left d (show 47 + (350 + 2 * u.toExpression.length) ≤
      400 + 2 * u.toExpression.length by omega)
    omega

end B0180.Ram
