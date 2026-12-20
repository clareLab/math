module

public import B0028.Raise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section

namespace B0028
open Finset B0021.Statements
noncomputable section

private theorem two_cases {R a m n : ℕ} (pos : 0 < n)
    (support : R^(5*n+13) ≤ 8*m^3) (fifth : a^5 ≤ m) :
    R^n * R^n ≤ m ∨ R^n * (4*a^2) ≤ m := by
  by_cases small : R ≤ 1
  · left
    rcases Nat.eq_zero_or_pos R with zero|one
    · simp [zero, pos.ne']
    have eq : R = 1 := by omega
    rw [eq, one_pow, one_mul]
    by_contra! h
    rw [eq, one_pow, show m = 0 by omega] at support
    norm_num at support
  right
  have large : 8*4^5 ≤ R^13 :=
    Nat.pow_le_pow_left (show 2 ≤ R by omega) 13
  have cubic : (R^n)^5 * 4^5 ≤ m^3 := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 8)
    calc
      _ = (R^n)^5*(8*4^5) := by ring
      _ ≤ (R^n)^5*R^13 := Nat.mul_le_mul_left _ large
      _ = R^(5*n+13) := by rw [← pow_mul, Nat.mul_comm n, ← pow_add]
      _ ≤ _ := support
  by_contra! h
  apply (Nat.pow_lt_pow_left h (by decide : 5 ≠ 0)).not_ge
  calc
    _ = ((R^n)^5 * 4^5) * (a^5)^2 := by ring
    _ ≤ m^3 * m^2 := Nat.mul_le_mul cubic (Nat.pow_le_pow_left fifth 2)
    _ = m^5 := by ring

variable {K I : Type*} [Field K] [Fintype I] {S T : Tensor I K}

theorem AfterMerging.six_block (same : AfterMerging S T) (n : ℕ) (pos : 0 < n) :
    Restricts (tensorPower S (6*n+13)) (tensorPower T n) := by
  cases isEmpty_or_nonempty I with
  | inl empty => exact ⟨fun _ _ _ => 0, fun y => isEmptyElim (y 0 ⟨0, pos⟩)⟩
  | inr nonempty =>
    obtain ⟨a, p₀, u₀, v₀, e₀, low⟩ := peak (tensorPower S n)
    obtain ⟨m, p, u, v, e, high⟩ := peak (tensorPower S (5*n+13))
    have amplified := amplification S n 5 13 pos (by decide) p₀ u₀ v₀ high
    rw [e₀] at amplified
    have cap := high.local_bound p
    rw [read_power, rank_repeat] at cap
    have target := Nat.pow_le_pow_left (same.local_rank p) n
    rw [show 6*n+13 = n+(5*n+13) by omega]
    apply concatenate S T p n (5*n+13)
    rcases two_cases pos cap amplified with basic|short
    · apply joint_restricts ((same p).raised n) _ u v
      rw [rank_repeat, rank_repeat, e]
      exact (Nat.mul_le_mul_right _ target).trans basic
    have slim := low.small p
    rw [read_power] at slim
    apply thin_joint_restricts ((same p).raised n) slim _ u v
    rw [rank_repeat, e]
    exact (Nat.mul_le_mul_right _ target).trans short

theorem AfterMerging.one_sixth (same : AfterMerging S T) : 1/6 ≤ conversionRate S T := by
  have lower (n : ℕ) (pos : 0 < n) :
      (n : ENNReal) / ((6*n+13 : ℕ) : ENNReal) ≤ conversionRate S T :=
    le_iSup_of_le (6*n+13) (le_iSup_of_le n (le_iSup_of_le (by omega : 0 < 6*n+13)
      (le_iSup_of_le (same.six_block n pos) le_rfl)))
  by_contra! small
  have ne : (1/6 : ENNReal) ≠ ⊤ := by norm_num
  have tiny := (ENNReal.toReal_lt_toReal small.ne_top ne).mpr small
  norm_num at tiny
  let r := (conversionRate S T).toReal
  have plus : 0 < 1-6*r := by unfold r; linarith
  obtain ⟨n, big⟩ := exists_nat_gt (13*r/(1-6*r))
  have pos : 0 < n := by
    have := (div_nonneg (mul_nonneg (by norm_num) (ENNReal.toReal_nonneg (a := conversionRate S T)))
      plus.le).trans_lt big
    exact_mod_cast this
  have ratio := ENNReal.toReal_mono small.ne_top (lower n pos)
  rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast] at ratio
  push_cast at ratio
  have a := (div_lt_iff₀ plus).mp big
  have b := (div_le_iff₀ (by positivity : 0 < 6*(n : ℝ)+13)).mp ratio
  unfold r at a
  linarith

theorem sixth
    (same : ∀ c : Fin 4 → Fin 4, ¬ Function.Injective c → GroupedEquivalent c S T) :
    1/6 ≤ conversionRate S T ∧ 1/6 ≤ conversionRate T S :=
  ⟨(linear_of_grouped same).one_sixth, (linear_of_grouped (grouped_symm same)).one_sixth⟩

end
end B0028
