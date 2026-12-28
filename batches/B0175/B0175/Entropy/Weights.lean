module

public import B0175.Chains.SolutionLimits
public import B0175.Entropy.SubseriesSum
public import Mathlib.Analysis.PSeries

@[expose] public section

namespace B0175

open Filter Topology Lueck

variable (S : Lueck.Setting)

theorem index_K_zero : (S.K 0).index = 1 :=
  Subgroup.index_eq_one.2 (eq_top_iff.2 fun _ _ => Subgroup.mem_comap.2
    (Setting.mem_N.2 fun _ hk => absurd hk (Nat.not_lt_zero _)))

open Classical in
noncomputable def levelIndex (k : ℕ) : ℕ :=
  Nat.findGreatest (fun i => (S.K i).index ≤ k + 2) k

open Classical in
theorem index_K_levelIndex_le (k : ℕ) : (S.K (levelIndex S k)).index ≤ k + 2 :=
  Nat.findGreatest_spec (P := fun i => (S.K i).index ≤ k + 2) (Nat.zero_le k)
    (by rw [index_K_zero]; omega)

open Classical in
theorem tendsto_levelIndex : Tendsto (levelIndex S) atTop atTop := by
  refine tendsto_atTop.2 fun I => ?_
  filter_upwards [eventually_ge_atTop (max I (S.K I).index)] with k hk
  exact Nat.le_findGreatest (le_of_max_le_left hk) (by have := le_of_max_le_right hk; omega)

noncomputable def solutionDensity (i : ℕ) : ℝ := Classical.choose (exists_tendsto_ν_inf_K S i)

theorem tendsto_solutionDensity (i : ℕ) :
    Tendsto (fun m => S.ν (S.N (m + 2) ⊓ S.K i)) atTop (𝓝 (solutionDensity S i)) :=
  (Classical.choose_spec (exists_tendsto_ν_inf_K S i)).1

theorem inv_index_le_solutionDensity (i : ℕ) :
    1 / ((S.K i).index : ℝ) ≤ solutionDensity S i :=
  (Classical.choose_spec (exists_tendsto_ν_inf_K S i)).2.1

theorem solutionDensity_le (i : ℕ) : solutionDensity S i ≤ (S.q : ℝ) ^ 2 / (S.K i).index :=
  (Classical.choose_spec (exists_tendsto_ν_inf_K S i)).2.2

theorem one_lt_q : 1 < S.q := by
  have h2 := S.prime.out.two_le
  have hl := S.h_large
  have h1 : 1 < S.h := by omega
  show 1 < S.h ^ 2
  calc 1 < S.h := h1
    _ ≤ S.h ^ 2 := Nat.le_self_pow two_ne_zero _

noncomputable def levelWeight (k : ℕ) : ℝ :=
  Real.log S.q * solutionDensity S (levelIndex S k) / (S.q : ℝ) ^ 2

theorem index_K_pos (i : ℕ) : (0 : ℝ) < (S.K i).index := by
  have := (Setting.hasPowerIndex_K (S := S) i).finiteIndex
  exact_mod_cast Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero

theorem log_q_pos : 0 < Real.log S.q := Real.log_pos (by exact_mod_cast one_lt_q S)

theorem q_sq_pos : (0 : ℝ) < (S.q : ℝ) ^ 2 := by
  have := one_lt_q S
  positivity

theorem levelWeight_ge (k : ℕ) :
    Real.log S.q / (S.q : ℝ) ^ 2 * (1 / ((k : ℝ) + 2)) ≤ levelWeight S k := by
  have h1 := inv_index_le_solutionDensity S (levelIndex S k)
  have h2 : 1 / ((k : ℝ) + 2) ≤ 1 / ((S.K (levelIndex S k)).index : ℝ) := by
    refine one_div_le_one_div_of_le (index_K_pos S _) ?_
    exact_mod_cast index_K_levelIndex_le S k
  rw [levelWeight, mul_div_right_comm]
  exact mul_le_mul_of_nonneg_left (h2.trans h1) (div_nonneg (log_q_pos S).le (q_sq_pos S).le)

theorem levelWeight_pos (k : ℕ) : 0 < levelWeight S k := by
  refine lt_of_lt_of_le ?_ (levelWeight_ge S k)
  exact mul_pos (div_pos (log_q_pos S) (q_sq_pos S)) (by positivity)

theorem levelWeight_le (k : ℕ) :
    levelWeight S k ≤ Real.log S.q / (S.K (levelIndex S k)).index := by
  have h := solutionDensity_le S (levelIndex S k)
  rw [levelWeight, div_le_div_iff₀ (q_sq_pos S) (index_K_pos S _)]
  calc Real.log S.q * solutionDensity S (levelIndex S k) * (S.K (levelIndex S k)).index
      ≤ Real.log S.q * ((S.q : ℝ) ^ 2 / (S.K (levelIndex S k)).index) *
          (S.K (levelIndex S k)).index :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (log_q_pos S).le)
          (index_K_pos S _).le
    _ = Real.log S.q * (S.q : ℝ) ^ 2 := by
        field_simp [(index_K_pos S (levelIndex S k)).ne']

theorem tendsto_levelWeight : Tendsto (levelWeight S) atTop (𝓝 0) := by
  have h : Tendsto (fun k => Real.log S.q / ((S.K (levelIndex S k)).index : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp
      ((Setting.tendsto_index_K (S := S)).comp (tendsto_levelIndex S)))
  exact squeeze_zero (fun k => (levelWeight_pos S k).le) (levelWeight_le S) h

theorem tsum_ofReal_levelWeight : ∑' k, ENNReal.ofReal (levelWeight S k) = ⊤ := by
  by_contra hne
  have hs := ENNReal.summable_toReal hne
  have hs' : Summable (levelWeight S) := by
    refine hs.congr fun k => ?_
    exact ENNReal.toReal_ofReal (levelWeight_pos S k).le
  have hc : Summable fun k : ℕ => Real.log S.q / (S.q : ℝ) ^ 2 * (1 / ((k : ℝ) + 2)) :=
    Summable.of_nonneg_of_le (fun k => mul_nonneg (div_nonneg (log_q_pos S).le
      (q_sq_pos S).le) (by positivity)) (levelWeight_ge S) hs'
  have hc' : Summable fun k : ℕ => 1 / ((k : ℝ) + 2) := by
    have := hc.mul_left ((S.q : ℝ) ^ 2 / Real.log S.q)
    refine this.congr fun k => ?_
    have hq0 : (S.q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := one_lt_q S; omega)
    field_simp [(log_q_pos S).ne', (q_sq_pos S).ne', hq0]
  have h2 : Summable fun n : ℕ => 1 / (n : ℝ) := by
    refine (summable_nat_add_iff 2).1 ?_
    exact hc'.congr fun k => by simp
  exact Real.not_summable_one_div_natCast h2

theorem exists_levelWeight_subseries (x : ENNReal) :
    ∃ T : Set ℕ, ∑' k, T.indicator (fun k => ENNReal.ofReal (levelWeight S k)) k = x :=
  exists_tsum_indicator_eq (fun _ => ENNReal.ofReal_ne_top)
    (by simpa using ENNReal.tendsto_ofReal (tendsto_levelWeight S))
    (tsum_ofReal_levelWeight S) x

theorem not_summable_levelWeight : ¬ Summable (levelWeight S) := fun h => by
  have e := tsum_ofReal_levelWeight S
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => (levelWeight_pos S k).le) h] at e
  exact ENNReal.ofReal_ne_top e

theorem log_q_mul_solutionDensity (k : ℕ) :
    Real.log S.q * solutionDensity S (levelIndex S k) = (S.q : ℝ) ^ 2 * levelWeight S k := by
  rw [levelWeight, mul_div_assoc', mul_comm ((S.q : ℝ) ^ 2), mul_div_assoc,
    div_self (q_sq_pos S).ne', mul_one]

theorem tendsto_log_q_mul_solutionDensity :
    Tendsto (fun k => Real.log S.q * solutionDensity S (levelIndex S k)) atTop (𝓝 0) := by
  have h := (tendsto_levelWeight S).const_mul ((S.q : ℝ) ^ 2)
  rw [mul_zero] at h
  exact h.congr fun k => (log_q_mul_solutionDensity S k).symm

theorem not_summable_log_q_mul_solutionDensity :
    ¬ Summable fun k => Real.log S.q * solutionDensity S (levelIndex S k) := fun h =>
  not_summable_levelWeight S ((h.mul_left ((S.q : ℝ) ^ 2)⁻¹).congr fun k => by
    rw [log_q_mul_solutionDensity, inv_mul_cancel_left₀ (q_sq_pos S).ne'])

end B0175
