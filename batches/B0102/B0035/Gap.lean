module

public import B0035.Lower
public import B0035.Permutation
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal

@[expose] public section

open Finset

namespace B0035
open Statements

variable {n a : ℕ} [NeZero n]

theorem adjMatrix_graphG (P : Params n a) (i j : ZMod n) :
    (graphG n a).adjMatrix ℝ i j = (aadj n a i j : ℝ) := by
  rw [SimpleGraph.adjMatrix_apply]
  unfold aadj abar fV
  have hv := ZMod.val_lt (i + j + 1)
  rw [fZ_of_lt P.a_le (by positivity) (by exact_mod_cast hv)]
  by_cases h : i = j
  · have hn : ¬ (graphG n a).Adj i j := fun hadj => hadj.1 h
    rw [ite_eq_right hn, ite_eq_left h]; simp
  · by_cases hc : (i + j + 1).val < a
    · have hy : (graphG n a).Adj i j := ⟨h, hc⟩
      rw [ite_eq_left hy, ite_eq_right h, ite_eq_left (by exact_mod_cast hc)]; simp
    · have hn : ¬ (graphG n a).Adj i j := fun hadj => hc hadj.2
      rw [ite_eq_right hn, ite_eq_right h, ite_eq_right (by exact_mod_cast hc)]; simp

theorem adjMatrix_graphH (P : Params n a) (u v : ZMod n) :
    (graphH n a).adjMatrix ℝ u v = (badj n a u v : ℝ) := by
  rw [SimpleGraph.adjMatrix_apply]
  unfold badj bbar fV
  have hv := ZMod.val_lt (u + v)
  rw [fZ_of_lt P.a_le (by positivity) (by exact_mod_cast hv)]
  by_cases h : u = v
  · have hn : ¬ (graphH n a).Adj u v := fun hadj => hadj.1 h
    rw [ite_eq_right hn, ite_eq_left h]; simp
  · by_cases hc : (u + v).val < a
    · have hy : (graphH n a).Adj u v := ⟨h, hc⟩
      rw [ite_eq_left hy, ite_eq_right h, ite_eq_left (by exact_mod_cast hc)]; simp
    · have hn : ¬ (graphH n a).Adj u v := fun hadj => hc hadj.2
      rw [ite_eq_right hn, ite_eq_right h, ite_eq_right (by exact_mod_cast hc)]; simp

theorem costPerm_eq (P : Params n a) (σ : Equiv.Perm (ZMod n)) :
    costPerm (graphG n a) (graphH n a) σ = cost n a (pm n σ) := by
  rw [cost_pm]
  unfold costPerm
  simp only [adjMatrix_graphG P, adjMatrix_graphH P]

theorem costOT_eq (P : Params n a) (Q : Matrix (ZMod n) (ZMod n) ℝ) :
    costOT (graphG n a) (graphH n a) Q = cost n a ((n : ℝ) • Q) / (n : ℝ) ^ 2 := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [eq_div_iff (pow_ne_zero 2 hn)]
  unfold costOT cost
  simp only [Finset.sum_mul, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [adjMatrix_graphG P, adjMatrix_graphH P]
  ring

theorem stochastic_of_coupling {Q : Matrix (ZMod n) (ZMod n) ℝ} (hQ : IsCoupling Q) :
    (n : ℝ) • Q ∈ doublyStochastic ℝ (ZMod n) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [mem_doublyStochastic_iff_sum]
  obtain ⟨h0, hr, hc⟩ := hQ
  simp only [Matrix.smul_apply, smul_eq_mul]
  refine ⟨fun i u => mul_nonneg (Nat.cast_nonneg n) (h0 i u), fun i => ?_, fun u => ?_⟩
  · rw [← Finset.mul_sum, hr i, ZMod.card]; field_simp
  · rw [← Finset.mul_sum, hc u, ZMod.card]; field_simp

theorem coupling_half : IsCoupling ((1 / (n : ℝ)) • qp n (1 / 2)) := by
  have hds := qp_mem (n := n) (p := 1 / 2) (by norm_num) (by norm_num)
  simp only [IsCoupling, Matrix.smul_apply, smul_eq_mul]
  refine ⟨fun i u => mul_nonneg (by positivity) (nonneg_of_mem_doublyStochastic hds),
    fun i => ?_, fun u => ?_⟩
  · rw [← Finset.mul_sum, sum_row_of_mem_doublyStochastic hds, ZMod.card]; ring
  · rw [← Finset.mul_sum, sum_col_of_mem_doublyStochastic hds, ZMod.card]; ring

theorem bdd_perm :
    BddBelow (Set.range fun σ : ZMod n ≃ ZMod n => costPerm (graphG n a) (graphH n a) σ) :=
  (Set.finite_range _).bddBelow

theorem bdd_coupling (P : Params n a) :
    BddBelow (Set.range fun Q : {Q : Matrix (ZMod n) (ZMod n) ℝ // IsCoupling Q} =>
      costOT (graphG n a) (graphH n a) Q.1) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨Q, rfl⟩
  show 0 ≤ costOT (graphG n a) (graphH n a) Q.1
  rw [costOT_eq P]
  exact div_nonneg ((two_le_cost P (stochastic_of_coupling Q.2)).trans' (by norm_num))
    (by positivity)

theorem deltaEd_bounds (P : Params n a) :
    2 * (n : ℝ) - 256 * n / Real.logb 2 n ≤ (n : ℝ) ^ 2 * deltaEd (graphG n a) (graphH n a) ∧
      (n : ℝ) ^ 2 * deltaEd (graphG n a) (graphH n a) ≤ 2 * n - 2 := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have e : (n : ℝ) ^ 2 * deltaEd (graphG n a) (graphH n a)
      = ⨅ σ : ZMod n ≃ ZMod n, costPerm (graphG n a) (graphH n a) σ := by
    unfold deltaEd; rw [ZMod.card]; field_simp
  rw [e]
  constructor
  · refine le_ciInf fun σ => ?_
    have h := cost_lower P 1 le_rfl (pm_mem σ) (pm_isBInt σ)
    rw [show eta 1 = 1 by simp [eta], one_pow, mul_one] at h
    rw [costPerm_eq P]
    linarith
  · refine (ciInf_le bdd_perm (Equiv.refl _)).trans_eq ?_
    rw [costPerm_eq P, pm_refl, cost_one P]

theorem deltaOT_bounds (P : Params n a) :
    2 ≤ (n : ℝ) ^ 2 * deltaOT (graphG n a) (graphH n a) ∧
      (n : ℝ) ^ 2 * deltaOT (graphG n a) (graphH n a) ≤ n + a - 1 ∧
      (n : ℝ) ^ 2 * costOT (graphG n a) (graphH n a) ((1 / (n : ℝ)) • qp n (1 / 2)) =
        n + a - 1 := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 :=
    pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))) 2
  have hhalf : (n : ℝ) ^ 2 * costOT (graphG n a) (graphH n a) ((1 / (n : ℝ)) • qp n (1 / 2))
      = n + a - 1 := by
    rw [costOT_eq P, mul_div_cancel₀ _ (pow_ne_zero 2 hn), smul_smul, mul_one_div_cancel hn,
      one_smul, cost_half P]
  have hne : Nonempty {Q : Matrix (ZMod n) (ZMod n) ℝ // IsCoupling Q} :=
    ⟨⟨_, coupling_half⟩⟩
  refine ⟨?_, ?_, hhalf⟩
  · have : 2 / (n : ℝ) ^ 2 ≤ deltaOT (graphG n a) (graphH n a) := le_ciInf fun Q => by
      rw [costOT_eq P]
      exact div_le_div_of_nonneg_right (two_le_cost P (stochastic_of_coupling Q.2)) hn2.le
    rw [div_le_iff₀ hn2] at this
    linarith
  · have h := ciInf_le (bdd_coupling P) ⟨_, coupling_half⟩
    have h' : (n : ℝ) ^ 2 * deltaOT (graphG n a) (graphH n a)
        ≤ (n : ℝ) ^ 2 * costOT (graphG n a) (graphH n a) ((1 / (n : ℝ)) • qp n (1 / 2)) :=
      mul_le_mul_of_nonneg_left h hn2.le
    rw [hhalf] at h'
    exact h'

theorem family_bounds (m : ℕ) (hm : 1 ≤ m) (hn : n = 6 * m + 2) (ha : a = 2 * m + 1) :
    (2 * (n : ℝ) - 256 * n / Real.logb 2 n ≤ (n : ℝ) ^ 2 * deltaEd (graphG n a) (graphH n a) ∧
      (n : ℝ) ^ 2 * deltaEd (graphG n a) (graphH n a) ≤ 2 * n - 2) ∧
    (2 ≤ (n : ℝ) ^ 2 * deltaOT (graphG n a) (graphH n a) ∧
      (n : ℝ) ^ 2 * deltaOT (graphG n a) (graphH n a) ≤ 8 * m + 2 ∧
      (n : ℝ) ^ 2 * costOT (graphG n a) (graphH n a) ((1 / (n : ℝ)) • qp n (1 / 2)) = 8 * m + 2) ∧
    0 < deltaOT (graphG n a) (graphH n a) ∧
    (3 / 2 - 256 / Real.logb 2 n) * deltaOT (graphG n a) (graphH n a) ≤
      deltaEd (graphG n a) (graphH n a) := by
  have P : Params n a := ⟨by omega, ⟨3 * m + 1, by omega⟩, ⟨m, by omega⟩, by omega, by omega⟩
  have hnR : (n : ℝ) = 6 * m + 2 := by rw [hn]; push_cast; ring
  have haR : (a : ℝ) = 2 * m + 1 := by rw [ha]; push_cast; ring
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨hE1, hE2⟩ := deltaEd_bounds P
  obtain ⟨hO1, hO2, hO3⟩ := deltaOT_bounds P
  have h8 : (n : ℝ) + a - 1 = 8 * m + 2 := by rw [hnR, haR]; ring
  rw [h8] at hO2 hO3
  have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 :=
    pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))) 2
  have hpos : 0 < deltaOT (graphG n a) (graphH n a) := by
    by_contra h
    push Not at h
    nlinarith
  refine ⟨⟨hE1, hE2⟩, ⟨hO1, hO2, hO3⟩, hpos, ?_⟩
  have hlog : 0 < Real.logb 2 n := Real.logb_pos (by norm_num) (by rw [hnR]; linarith)
  set c := 3 / 2 - 256 / Real.logb 2 n with hc
  rcases le_or_gt c 0 with hc0 | hc0
  · have hEd0 : 0 ≤ deltaEd (graphG n a) (graphH n a) := by
      unfold deltaEd
      refine div_nonneg (le_ciInf fun σ => ?_) (sq_nonneg _)
      rw [costPerm_eq P]
      exact (two_le_cost P (pm_mem σ)).trans' (by norm_num)
    nlinarith
  · have key : c * (8 * m + 2) ≤ 2 * (n : ℝ) - 256 * n / Real.logb 2 n := by
      rw [hc]
      have : 256 * (n : ℝ) / Real.logb 2 n - 256 / Real.logb 2 n * (8 * m + 2)
          = -(512 * m) / Real.logb 2 n := by rw [hnR]; field_simp; ring
      have hneg : -(512 * (m : ℝ)) / Real.logb 2 n ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) hlog.le
      nlinarith
    have h1 : c * ((n : ℝ) ^ 2 * deltaOT (graphG n a) (graphH n a)) ≤ c * (8 * m + 2) :=
      mul_le_mul_of_nonneg_left hO2 hc0.le
    have h2 : c * deltaOT (graphG n a) (graphH n a) * (n : ℝ) ^ 2
        ≤ deltaEd (graphG n a) (graphH n a) * (n : ℝ) ^ 2 := by
      nlinarith
    exact le_of_mul_le_mul_right h2 hn2

theorem exists_three_halves_gap (ε : ℝ) (hε : 0 < ε) :
    ∃ (V : Type) (_ : Fintype V) (G H : SimpleGraph V) (_ : DecidableRel G.Adj)
      (_ : DecidableRel H.Adj),
      0 < deltaOT G H ∧ (3 / 2 - ε) * deltaOT G H ≤ deltaEd G H := by
  obtain ⟨K, hK⟩ := exists_nat_gt (256 / ε)
  set m := 2 ^ K with hm
  have hm1 : 1 ≤ m := Nat.one_le_two_pow
  have : NeZero (6 * m + 2) := ⟨by omega⟩
  obtain ⟨-, -, hpos, hgap⟩ := family_bounds (n := 6 * m + 2) (a := 2 * m + 1) m hm1 rfl rfl
  refine ⟨ZMod (6 * m + 2), inferInstance, graphG (6 * m + 2) (2 * m + 1),
    graphH (6 * m + 2) (2 * m + 1), inferInstance, inferInstance, hpos, ?_⟩
  have hnR : ((6 * m + 2 : ℕ) : ℝ) = 6 * (2 : ℝ) ^ K + 2 := by rw [hm]; push_cast; ring
  have hlogK : (K : ℝ) < Real.logb 2 ((6 * m + 2 : ℕ) : ℝ) := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity), Real.rpow_natCast, hnR]
    have : (0 : ℝ) < 2 ^ K := by positivity
    linarith
  have hlog : 0 < Real.logb 2 ((6 * m + 2 : ℕ) : ℝ) :=
    lt_of_le_of_lt (Nat.cast_nonneg K) hlogK
  have hsmall : 256 / Real.logb 2 ((6 * m + 2 : ℕ) : ℝ) ≤ ε := by
    rw [div_le_iff₀ hlog]
    have h1 : 256 / ε < Real.logb 2 ((6 * m + 2 : ℕ) : ℝ) := lt_trans hK hlogK
    rw [div_lt_iff₀ hε] at h1
    linarith
  have h := mul_le_mul_of_nonneg_right (show 3 / 2 - ε ≤ 3 / 2 - 256 / Real.logb 2
    ((6 * m + 2 : ℕ) : ℝ) by linarith) hpos.le
  exact h.trans hgap

end B0035
