module

public import B0180.Algorithm.Assembly
import Mathlib.Tactic.Linarith

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

variable {d n r c Q base : ℕ}

def radiusMultiplier (d : ℕ) := 2 ^ (2 ^ (d * 6) - 1)

theorem radiusMultiplier_bound (hd : 2 ≤ d) :
    2 ^ (d ^ 2 + 6 * d + 11) ≤ radiusMultiplier d := by
  have ht : d + 6 ≤ 2 ^ (d + 2) := by
    rw [pow_add]
    have h : d < 2 ^ d := Nat.lt_two_pow_self
    omega
  have he : d ^ 2 + 6 * d + 11 + 1 ≤ 2 ^ (d * 6) := by
    calc
      _ ≤ (d + 6) ^ 2 := by nlinarith
      _ ≤ (2 ^ (d + 2)) ^ 2 := Nat.pow_le_pow_left ht _
      _ ≤ _ := by
        rw [← pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by omega)
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem radiusMultiplier_ge (hd : 2 ≤ d) : 2 ≤ radiusMultiplier d ∧ c0B d ≤ radiusMultiplier d :=
  ⟨le_trans (show 2 ^ 1 ≤ 2 ^ (d ^ 2 + 6 * d + 11) from
    Nat.pow_le_pow_right (by decide) (by omega)) (radiusMultiplier_bound hd),
    (le_two_pow_of_le (c0B_le d) (show d ^ 2 + 3 * d + 2 ≤ d ^ 2 + 6 * d + 11 by omega)).trans
      (radiusMultiplier_bound hd)⟩

theorem radiusMultiplier_mul_le (d : ℕ) (hr : r ≤ n) :
    radiusMultiplier d * r ≤ (n + 2) ^ 2 ^ (d * 6) := by
  have he : 1 ≤ 2 ^ (d * 6) := Nat.one_le_two_pow
  refine (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega : 2 ≤ n + 2) (2 ^ (d * 6) - 1))
    (show r ≤ n + 2 by omega)).trans ?_
  rw [← pow_succ, Nat.sub_add_cancel he]

def workingRadius : Command :=
  .seq (mulPower 126 127 1 2 (inputDim * 6))
    (mulPower 114 127 (.var 40) 2 (.var 126 - 1))

def workingRadiusCost (d : ℕ) := 200 + d * 6 * 110 + 2 ^ (d * 6) * 110

theorem triple_workingRadius {F : State → Prop} (hd : 2 ≤ d) (hc : 10 ≤ c)
    (hQ : Q = (n + 2) ^ 2 ^ (d * c))
    (h114 : VarStable F 114) (h126 : VarStable F 126) (h127 : VarStable F 127)
    (hDim : ∀ σ, F σ → inputDim.val Q base σ = d)
    (h40 : ∀ σ, F σ → σ.arrays 1 40 = r) (hr : r ≤ n) :
    Triple Q base workingRadius F (fun σ => F σ ∧ σ.arrays 1 114 = (radiusMultiplier d * r : ℕ))
      (workingRadiusCost d) := by
  have hh : (n + 2) ^ 2 ^ (d * 6) ≤ Q := by
    rw [hQ]
    exact Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left d (by omega)))
  have he : 2 ^ (d * 6) ≤ Q := by
    have hu : 2 ^ (d * 6) < 2 ^ 2 ^ (d * 6) := Nat.lt_two_pow_self
    exact hu.le.trans ((Nat.pow_le_pow_left (by omega : 2 ≤ n + 2) _).trans hh)
  have he' : d * 6 < 2 ^ (d * 6) := Nat.lt_two_pow_self
  have first := triple_mulPower (u := 1) (v := 2) (e := inputDim * 6)
    (show 126 ≠ 127 by decide) h126 h127 (fun _ _ => Term.val_ofNat 1)
    (fun _ _ => Term.val_ofNat 2) (fun σ h =>
      Term.val_mul_nat (hDim σ h) (Term.val_ofNat 6) (by omega))
    (by decide) (by rw [one_mul]; exact he)
  rw [one_mul] at first
  let G := fun σ => F σ ∧ σ.arrays 1 126 = ((2 ^ (d * 6) : ℕ) : ℤ)
  have second := triple_mulPower (F := G) (Q := Q) (base := base) (u := .var 40) (v := 2)
    (e := .var 126 - 1) (show 114 ≠ 127 by decide)
    (h114.and (varStable_var (by decide) _)) (h127.and (varStable_var (by decide) _))
    (fun σ h => Term.val_var_nat (h40 σ h.1)) (fun _ _ => Term.val_ofNat 2)
    (fun σ h => Term.val_sub_nat (Term.val_var_nat h.2) (Term.val_ofNat 1) Nat.one_le_two_pow he)
    (by decide) (by rw [Nat.mul_comm]; exact (radiusMultiplier_mul_le d hr).trans hh)
  rw [Nat.mul_comm r] at second
  refine (first.seq second).mono (fun _ h => h) (fun _ h => ⟨h.1.1, h.2⟩) ?_
  simp only [workingRadiusCost, inputDim, Term.toExpression_mul, Term.toExpression_input,
    Term.toExpression_sub, Term.toExpression_ofNat, Term.toExpression_var,
    Expression.length, length_systemCell, length_wrapExpression]
  omega

end B0180.Ram
