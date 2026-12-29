module

public import B0180.Algorithm.Slot
import Mathlib.Tactic.Linarith

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

open Finset

variable {d Q base : ℕ}

def absTerm (e : Term) : Term := e * (1 - 2 * .lt e 0)

theorem val_absTerm {σ : State} {e : Term} {v : ℤ} (he : e.val Q base σ = v)
    (hQ : 2 ≤ Q) (hv : v.natAbs ≤ Q) :
    (absTerm e).val Q base σ = (v.natAbs : ℤ) := by
  unfold absTerm
  rw [Term.val_mul, he, Term.val_sub, Term.val_mul, Term.val_lt, he,
    Term.val_ofNat, Term.val_ofNat, Term.val_ofNat, Nat.cast_zero, Nat.cast_one,
    show ((2 : ℕ) : ℤ) = 2 by rfl]
  split_ifs with h
  · rw [mul_one, wrap_of_abs_le (v := 2) (by norm_num; omega),
      wrap_of_abs_le (v := 1 - 2) (by norm_num; omega)]
    have h' : v * (1 - 2) = (v.natAbs : ℤ) := by omega
    rw [h', wrap_nat hv]
  · rw [mul_zero, wrap_of_abs_le (v := 0) (by simp), sub_zero,
      wrap_of_abs_le (v := 1) (by norm_num; omega), mul_one]
    exact (wrap_of_abs_le (by rw [Int.abs_eq_natAbs]; omega)).trans (by omega)

def lengthCommand (a : ℕ) : Command :=
  .seq (.assign 122 0)
    (.loop 70 inputDim (.assign 122 (.var 122 + absTerm (.get a (.var 70)))))

def coordinateLength (w : Fin d → ℤ) (i : ℕ) : ℕ :=
  if h : i < d then (w ⟨i, h⟩).natAbs else 0

theorem sum_coordinateLength (w : Fin d → ℤ) :
    ∑ i ∈ range d, coordinateLength w i = l1 w := by
  unfold l1
  rw [← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun t _ => by simp [coordinateLength, t.2]

theorem triple_length {a : ℕ} {w : Fin d → ℤ} {F : State → Prop}
    (h70 : VarStable F 70) (h122 : VarStable F 122)
    (hd : ∀ σ, F σ → inputDim.val Q base σ = d) (hs : ∀ σ, F σ → Slot d a w σ)
    (hdQ : d < Q) (hQ : 2 ≤ Q) (hw : l1 w ≤ Q) :
    Triple Q base (lengthCommand a) F (fun σ => F σ ∧ σ.arrays 1 122 = l1 w)
      (60 + d * 300) := by
  let c := coordinateLength w
  have init : Triple Q base (.assign 122 0) F (fun σ => F σ ∧ σ.arrays 1 122 = (↑(0 : ℕ) : ℤ))
      8 := Triple.assign fun σ h => ⟨h122 σ _ h, write_var_self _ _ _⟩
  have loop := Triple.loop_sum (Q := Q) (base := base) (F := F)
    (b := .assign 122 (.var 122 + absTerm (.get a (.var 70))))
    (e := inputDim) (N := d) (c := c) (a := 0) (T := 250) (show 70 ≠ 122 by decide)
    (fun σ h => by rw [hd σ h, Int.toNat_natCast]) (fun σ j h => h70 σ _ h)
    (fun i hi => by
      refine (Triple.assign fun σ h => ?_).mono (fun _ h => h) (fun _ h => h)
        (by simp [absTerm, Expression.length])
      obtain ⟨hf, hi', he⟩ := h
      have e := (Term.val_get_nat (Q := Q) (base := base) a (Term.val_var_nat hi')
        (hi.trans hdQ)).trans (hs _ hf ⟨i, hi⟩)
      have ea : (absTerm (.get a (.var 70))).val Q base σ = (c i : ℤ) := by
        rw [val_absTerm e hQ ((natAbs_le_l1 w _).trans hw)]
        simp [c, coordinateLength, hi]
      refine ⟨h122 σ _ hf, ?_⟩
      rw [write_var_self]
      apply Term.val_add_nat (Term.val_var_nat he) ea
      rw [zero_add, ← sum_range_succ]
      refine (sum_le_sum_of_subset (range_mono hi)).trans ?_
      exact (sum_coordinateLength w).le.trans hw)
  refine (init.seq loop).mono (fun _ h => h) (fun σ h => ⟨h.1, ?_⟩) ?_
  · rw [h.2, zero_add, sum_coordinateLength]
  · simp only [inputDim, Term.toExpression_input, Term.toExpression_ofNat,
      Expression.length, length_systemCell]
    omega

end B0180.Ram
