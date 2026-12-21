module

public import B0035.Gap
import Mathlib.Algebra.Order.Star.Real

@[expose] public section

open Finset

namespace B0035
open Statements

noncomputable section

def pOf (b : ℕ) : ℝ := if Even b then 1 / 2 else ((b : ℝ) - 1) / (2 * b)

end

variable {n a : ℕ} [NeZero n] {Q : Matrix (ZMod n) (ZMod n) ℝ}

theorem pOf_mem (b : ℕ) (hb : 1 ≤ b) : 0 ≤ pOf b ∧ pOf b ≤ 1 := by
  unfold pOf
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  split_ifs
  · constructor <;> norm_num
  · constructor
    · exact div_nonneg (by linarith) (by positivity)
    · rw [div_le_one (by positivity)]; linarith

theorem two_pOf_sub_one_sq (b : ℕ) (hb : 1 ≤ b) : (2 * pOf b - 1) ^ 2 = eta b ^ 2 := by
  unfold pOf eta
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  by_cases he : Even b
  · rw [ite_eq_left he, ite_eq_right (Nat.not_odd_iff_even.mpr he)]; norm_num
  · rw [ite_eq_right he, ite_eq_left (Nat.not_even_iff_odd.mp he)]
    field_simp
    ring

omit [NeZero n] in
theorem qp_isBInt (b : ℕ) (hb : 1 ≤ b) : IsBInt n b (qp n (pOf b)) := by
  intro i u
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have key : ∃ k₁ k₂ : ℤ, (b : ℝ) * (1 - pOf b) = k₁ ∧ (b : ℝ) * pOf b = k₂ := by
    unfold pOf
    by_cases he : Even b
    · obtain ⟨c, hc⟩ := he
      refine ⟨c, c, ?_, ?_⟩ <;> rw [ite_eq_left ⟨c, hc⟩, hc] <;> push_cast <;> ring
    · obtain ⟨c, hc⟩ := Nat.not_even_iff_odd.mp he
      refine ⟨c + 1, c, ?_, ?_⟩ <;> rw [ite_eq_right he, hc] <;> push_cast <;> field_simp <;> ring
  obtain ⟨k₁, k₂, h₁, h₂⟩ := key
  refine ⟨(if u = i then k₁ else 0) + (if u = i + 1 then k₂ else 0), ?_⟩
  unfold qp
  push_cast
  rw [mul_add]
  congr 1 <;> split_ifs <;> simp [h₁, h₂]

theorem shift_cost_exact (P : Params n a) (b : ℕ) (hb : 1 ≤ b) :
    qp n (pOf b) ∈ doublyStochastic ℝ (ZMod n) ∧ IsBInt n b (qp n (pOf b)) ∧
      cost n a (qp n (pOf b)) = n + a - 1 + (n - a - 1) * eta b ^ 2 := by
  obtain ⟨h0, h1⟩ := pOf_mem b hb
  refine ⟨qp_mem h0 h1, qp_isBInt b hb, ?_⟩
  rw [cost_qp P, two_pOf_sub_one_sq b hb]

theorem bdd_db {b : ℕ} : BddBelow (Set.range fun Q : {Q : Matrix (ZMod n) (ZMod n) ℝ //
    Q ∈ doublyStochastic ℝ (ZMod n) ∧ IsBInt n b Q} => cost n a Q.1) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨Q, rfl⟩
  exact cost_nonneg Q.2.1

theorem bdd_dinf : BddBelow (Set.range fun Q : {Q : Matrix (ZMod n) (ZMod n) ℝ //
    Q ∈ doublyStochastic ℝ (ZMod n)} => cost n a Q.1) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨Q, rfl⟩
  exact cost_nonneg Q.2

theorem db_bounds (P : Params n a) (b : ℕ) (hb : 1 ≤ b) :
    (n : ℝ) + a + (n - a) * eta b ^ 2 - 256 * n / Real.logb 2 n ≤ db n a b ∧
      db n a b ≤ n + a - 1 + (n - a - 1) * eta b ^ 2 := by
  obtain ⟨hm, hI, hc⟩ := shift_cost_exact P b hb
  have hne : Nonempty {Q : Matrix (ZMod n) (ZMod n) ℝ //
      Q ∈ doublyStochastic ℝ (ZMod n) ∧ IsBInt n b Q} := ⟨⟨_, hm, hI⟩⟩
  refine ⟨le_ciInf fun Q => cost_lower P b hb Q.2.1 Q.2.2, ?_⟩
  rw [← hc]
  exact ciInf_le bdd_db ⟨_, hm, hI⟩

theorem dinf_bounds (P : Params n a) :
    (n : ℝ) + a - 256 * n / Real.logb 2 n ≤ dinf n a ∧ dinf n a ≤ n + a - 1 := by
  have hm := qp_mem (n := n) (p := 1 / 2) (by norm_num) (by norm_num)
  have hne : Nonempty {Q : Matrix (ZMod n) (ZMod n) ℝ // Q ∈ doublyStochastic ℝ (ZMod n)} :=
    ⟨⟨_, hm⟩⟩
  refine ⟨le_ciInf fun Q => cost_lower_infty P Q.2, ?_⟩
  rw [← cost_half P]
  exact ciInf_le bdd_dinf ⟨_, hm⟩

theorem coupling_of_stochastic (hQ : Q ∈ doublyStochastic ℝ (ZMod n)) :
    IsCoupling ((1 / (n : ℝ)) • Q) := by
  simp only [IsCoupling, Matrix.smul_apply, smul_eq_mul]
  refine ⟨fun i u => mul_nonneg (by positivity) (nonneg_of_mem_doublyStochastic hQ),
    fun i => ?_, fun u => ?_⟩
  · rw [← Finset.mul_sum, sum_row_of_mem_doublyStochastic hQ, ZMod.card]; ring
  · rw [← Finset.mul_sum, sum_col_of_mem_doublyStochastic hQ, ZMod.card]; ring

theorem deltaOT_eq_dinf (P : Params n a) :
    deltaOT (graphG n a) (graphH n a) = dinf n a / (n : ℝ) ^ 2 := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 :=
    pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))) 2
  have hm := qp_mem (n := n) (p := 1 / 2) (by norm_num) (by norm_num)
  have hne : Nonempty {Q : Matrix (ZMod n) (ZMod n) ℝ // Q ∈ doublyStochastic ℝ (ZMod n)} :=
    ⟨⟨_, hm⟩⟩
  have hne' : Nonempty {Q : Matrix (ZMod n) (ZMod n) ℝ // IsCoupling Q} :=
    ⟨⟨_, coupling_of_stochastic hm⟩⟩
  have hsc : ∀ Q : Matrix (ZMod n) (ZMod n) ℝ, (n : ℝ) • ((1 / (n : ℝ)) • Q) = Q := by
    intro Q; rw [smul_smul, mul_one_div_cancel hn, one_smul]
  apply le_antisymm
  · rw [le_div_iff₀ hn2, mul_comm]
    refine le_ciInf fun Q => ?_
    have h := ciInf_le (bdd_coupling P) ⟨_, coupling_of_stochastic Q.2⟩
    rw [costOT_eq P, hsc] at h
    unfold deltaOT
    rw [le_div_iff₀ hn2] at h
    linarith
  · unfold deltaOT
    refine le_ciInf fun Q => ?_
    rw [costOT_eq P]
    exact div_le_div_of_nonneg_right (ciInf_le bdd_dinf ⟨_, stochastic_of_coupling Q.2⟩) hn2.le

end B0035
