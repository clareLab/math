module

public import B0085.Marginal
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace B0085

open Matrix Statements B0031.Statements
open scoped ComplexOrder Kronecker

section Levels

variable {n : ℕ}

noncomputable def levelProjection (J : Fin n → Fin 2) : Matrix (Fin n → Pair) (Fin n → Pair) ℂ :=
  piKronecker fun i => singletLevel (J i)

theorem levelProjection_mul (J K : Fin n → Fin 2) :
    levelProjection J * levelProjection K = if J = K then levelProjection J else 0 := by
  rw [levelProjection, levelProjection, piKronecker_mul]
  simp only [singletLevel_mul]
  split_ifs with h
  · subst h
    simp
  · obtain ⟨i, hi⟩ : ∃ i, J i ≠ K i := by
      by_contra hc
      push Not at hc
      exact h (funext hc)
    ext x y
    simp only [piKronecker_apply, Matrix.zero_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem conjTranspose_levelProjection (J : Fin n → Fin 2) :
    (levelProjection J)ᴴ = levelProjection J := by
  rw [levelProjection, conjTranspose_piKronecker]
  simp only [conjTranspose_singletLevel]

theorem posSemidef_levelProjection (J : Fin n → Fin 2) : (levelProjection J).PosSemidef := by
  have h := posSemidef_self_mul_conjTranspose (levelProjection J)
  simpa [conjTranspose_levelProjection, levelProjection_mul] using h

theorem sum_levelProjection : ∑ J : Fin n → Fin 2, levelProjection J = 1 := by
  simp only [levelProjection]
  rw [← piKronecker_sum (fun _ j => singletLevel j)]
  simp only [sum_singletLevel, piKronecker_one]

noncomputable def levelWeights (J : Fin n → Fin 2) : ℝ := ∏ i, levelWeight (J i)

theorem levelWeight_nonneg (j : Fin 2) : 0 ≤ levelWeight j := by
  unfold levelWeight
  split_ifs <;> norm_num

theorem levelWeights_nonneg (J : Fin n → Fin 2) : 0 ≤ levelWeights J :=
  Finset.prod_nonneg fun i _ => levelWeight_nonneg (J i)

theorem levelWeights_mul_trace (J : Fin n → Fin 2) :
    (levelWeights J : ℂ) * (levelProjection J).trace = (1 / 2 : ℂ) ^ n := by
  rw [levelProjection, trace_piKronecker, levelWeights, Complex.ofReal_prod,
    ← Finset.prod_mul_distrib]
  simp only [levelWeight_mul_trace, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem piKronecker_singleMarginal :
    piKronecker (fun _ : Fin n => singleMarginal cutAB) =
      ∑ J : Fin n → Fin 2, (levelWeights J : ℂ) • levelProjection J := by
  rw [singleMarginal_cutAB_eq_sum, piKronecker_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [piKronecker_smul, levelWeights, Complex.ofReal_prod]
  rfl

noncomputable def zeroCount (J : Fin n → Fin 2) : ℝ := ∑ i, if J i = 0 then (1 : ℝ) else 0

theorem levelWeight_eq_exp (j : Fin 2) :
    levelWeight j = Real.exp (-Real.log 6 + Real.log 3 * (if j = 0 then 1 else 0)) := by
  have h6 : Real.exp (-Real.log 6) = 1 / 6 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  have h3 : Real.exp (Real.log 3) = 3 := Real.exp_log (by norm_num)
  fin_cases j
  · show (1 / 2 : ℝ) = Real.exp (-Real.log 6 + Real.log 3 * 1)
    rw [mul_one, Real.exp_add, h6, h3]
    norm_num
  · show (1 / 6 : ℝ) = Real.exp (-Real.log 6 + Real.log 3 * 0)
    rw [mul_zero, add_zero, h6]

theorem levelWeights_eq_exp (J : Fin n → Fin 2) :
    levelWeights J = Real.exp (-(n * Real.log 6) + Real.log 3 * zeroCount J) := by
  rw [levelWeights, Finset.prod_congr rfl (fun i _ => levelWeight_eq_exp (J i)), ← Real.exp_sum]
  congr 1
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, zeroCount,
    Finset.mul_sum, nsmul_eq_mul]
  ring

theorem half_mul_exp_add_half_le (s : ℝ) :
    1 / 2 * Real.exp s + 1 / 2 ≤ Real.exp (s / 2 + s ^ 2 / 8) := by
  have hc := Real.cosh_le_exp_half_sq (s / 2)
  rw [Real.cosh_eq] at hc
  have e1 : Real.exp (s / 2) * Real.exp (s / 2) = Real.exp s := by
    rw [← Real.exp_add]
    ring_nf
  have e2 : Real.exp (s / 2) * Real.exp (-(s / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have e3 : 1 / 2 * Real.exp s + 1 / 2 =
      Real.exp (s / 2) * ((Real.exp (s / 2) + Real.exp (-(s / 2))) / 2) := by
    linear_combination (-1 / 2 : ℝ) * e1 + (-1 / 2 : ℝ) * e2
  rw [e3, show s / 2 + s ^ 2 / 8 = s / 2 + (s / 2) ^ 2 / 2 by ring, Real.exp_add]
  exact mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le

theorem sum_removed_le {t : ℝ} (ht : 0 ≤ t) :
    ∑ J : Fin n → Fin 2, (if zeroCount J ≤ n * (1 / 2 + t) then 0 else (1 / 2 : ℝ) ^ n) ≤
      Real.exp (-(2 * t ^ 2 * n)) := by
  set s := 4 * t with hs
  have hs0 : 0 ≤ s := by positivity
  have h1 : ∀ J : Fin n → Fin 2,
      (if zeroCount J ≤ n * (1 / 2 + t) then 0 else (1 / 2 : ℝ) ^ n) ≤
        Real.exp (-(s * (n * (1 / 2 + t)))) *
          ∏ i, (1 / 2 * Real.exp (s * (if J i = 0 then 1 else 0))) := by
    intro J
    have e : Real.exp (-(s * (n * (1 / 2 + t)))) *
        ∏ i, (1 / 2 * Real.exp (s * (if J i = 0 then 1 else 0))) =
          (1 / 2 : ℝ) ^ n * Real.exp (s * (zeroCount J - n * (1 / 2 + t))) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← Real.exp_sum, ← mul_assoc, mul_comm (Real.exp _) ((1 / 2 : ℝ) ^ n), mul_assoc,
        ← Real.exp_add, zeroCount, ← Finset.mul_sum]
      congr 2
      ring
    rw [e]
    split_ifs with h
    · positivity
    · push Not at h
      have h2 : 1 ≤ Real.exp (s * (zeroCount J - n * (1 / 2 + t))) :=
        Real.one_le_exp (mul_nonneg hs0 (by linarith))
      have h3 : (0 : ℝ) < (1 / 2) ^ n := by positivity
      nlinarith
  have h4 : ∑ J : Fin n → Fin 2, ∏ i, (1 / 2 * Real.exp (s * (if J i = 0 then 1 else 0))) =
      (1 / 2 * Real.exp s + 1 / 2) ^ n := by
    rw [← Fintype.prod_sum (fun _ j => 1 / 2 * Real.exp (s * (if j = 0 then 1 else 0))),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fin.sum_univ_two]
    simp
  calc ∑ J : Fin n → Fin 2, (if zeroCount J ≤ n * (1 / 2 + t) then 0 else (1 / 2 : ℝ) ^ n)
      ≤ ∑ J : Fin n → Fin 2, Real.exp (-(s * (n * (1 / 2 + t)))) *
          ∏ i, (1 / 2 * Real.exp (s * (if J i = 0 then 1 else 0))) :=
        Finset.sum_le_sum fun J _ => h1 J
    _ = Real.exp (-(s * (n * (1 / 2 + t)))) * (1 / 2 * Real.exp s + 1 / 2) ^ n := by
        rw [← Finset.mul_sum, h4]
    _ ≤ Real.exp (-(s * (n * (1 / 2 + t)))) * Real.exp (s / 2 + s ^ 2 / 8) ^ n := by
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (half_mul_exp_add_half_le s) n) (Real.exp_pos _).le
    _ = Real.exp (-(2 * t ^ 2 * n)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, hs]
        congr 1
        ring

end Levels

section Typical

variable (n : ℕ)

noncomputable def typicalThreshold : ℝ := n * (1 / 2 + 1 / (2000 * Real.log 3))

noncomputable def keptWeight (J : Fin n → Fin 2) : ℝ :=
  if zeroCount J ≤ typicalThreshold n then levelWeights J else 0

noncomputable def removedWeight : ℝ :=
  ∑ J : Fin n → Fin 2, (if zeroCount J ≤ typicalThreshold n then 0 else (1 / 2 : ℝ) ^ n)

noncomputable def typicalPart : Matrix (Fin n → Pair) (Fin n → Pair) ℂ :=
  ∑ J : Fin n → Fin 2, (keptWeight n J : ℂ) • levelProjection J

noncomputable def eigenvalueBound : ℝ :=
  Real.exp (-(n * Real.log 6) + Real.log 3 * typicalThreshold n)

variable {n}

theorem keptWeight_nonneg (J : Fin n → Fin 2) : 0 ≤ keptWeight n J := by
  unfold keptWeight
  split_ifs
  · exact levelWeights_nonneg J
  · exact le_rfl

theorem removedWeight_nonneg : 0 ≤ removedWeight n :=
  Finset.sum_nonneg fun J _ => by split_ifs <;> positivity

theorem sum_half_pow {K : Type} [Field K] [CharZero K] :
    ∑ _J : Fin n → Fin 2, (1 / 2 : K) ^ n = 1 := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  rw [← mul_pow]
  norm_num

theorem posSemidef_typicalPart : (typicalPart n).PosSemidef :=
  posSemidef_sum_smul _ posSemidef_levelProjection _ keptWeight_nonneg

theorem trace_typicalPart : (typicalPart n).trace = ((1 - removedWeight n : ℝ) : ℂ) := by
  have h : ∀ J : Fin n → Fin 2, (keptWeight n J : ℂ) * (levelProjection J).trace =
      ((if zeroCount J ≤ typicalThreshold n then (1 / 2 : ℝ) ^ n else 0 : ℝ) : ℂ) := by
    intro J
    unfold keptWeight
    split_ifs
    · rw [levelWeights_mul_trace]
      norm_num
    · simp
  have h2 : ∑ J : Fin n → Fin 2,
      (if zeroCount J ≤ typicalThreshold n then (1 / 2 : ℝ) ^ n else 0) = 1 - removedWeight n := by
    rw [removedWeight, eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
    refine (Finset.sum_congr rfl fun J _ => ?_).trans sum_half_pow
    split_ifs <;> ring
  rw [typicalPart, trace_sum]
  simp only [trace_smul, smul_eq_mul, h]
  rw [← Complex.ofReal_sum, h2]

theorem posSemidef_piKronecker_singleMarginal :
    (piKronecker (fun _ : Fin n => singleMarginal cutAB)).PosSemidef := by
  rw [piKronecker_singleMarginal]
  exact posSemidef_sum_smul _ posSemidef_levelProjection _ levelWeights_nonneg

theorem trace_piKronecker_singleMarginal :
    (piKronecker (fun _ : Fin n => singleMarginal cutAB)).trace = 1 := by
  rw [piKronecker_singleMarginal, trace_sum]
  simp only [trace_smul, smul_eq_mul, levelWeights_mul_trace]
  exact sum_half_pow

theorem levelWeights_le_bound {J : Fin n → Fin 2} (h : zeroCount J ≤ typicalThreshold n) :
    levelWeights J ≤ eigenvalueBound n := by
  rw [levelWeights_eq_exp, eigenvalueBound]
  apply Real.exp_le_exp.mpr
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  nlinarith

theorem posSemidef_bound_sub_typicalPart :
    ((eigenvalueBound n : ℂ) • (1 : Matrix (Fin n → Pair) (Fin n → Pair) ℂ) -
      typicalPart n).PosSemidef := by
  have e : (eigenvalueBound n : ℂ) • (1 : Matrix (Fin n → Pair) (Fin n → Pair) ℂ) -
      typicalPart n = ∑ J : Fin n → Fin 2,
        ((eigenvalueBound n - keptWeight n J : ℝ) : ℂ) • levelProjection J := by
    rw [← sum_levelProjection (n := n), Finset.smul_sum, typicalPart, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [Complex.ofReal_sub, sub_smul]
  rw [e]
  refine posSemidef_sum_smul _ posSemidef_levelProjection _ fun J => ?_
  unfold keptWeight
  split_ifs with h
  · exact sub_nonneg.mpr (levelWeights_le_bound h)
  · rw [sub_zero, eigenvalueBound]
    exact (Real.exp_pos _).le

noncomputable def sqrtFactor : Matrix (Fin n → Pair) (Fin n → Pair) ℂ :=
  ∑ J : Fin n → Fin 2, (Real.sqrt (levelWeights J) : ℂ) • levelProjection J

noncomputable def keptFactor : Matrix (Fin n → Pair) (Fin n → Pair) ℂ :=
  ∑ J : Fin n → Fin 2,
    ((if zeroCount J ≤ typicalThreshold n then Real.sqrt (levelWeights J) else 0 : ℝ) : ℂ) •
      levelProjection J

theorem sqrtFactor_mul_conjTranspose :
    sqrtFactor (n := n) * (sqrtFactor (n := n))ᴴ =
      piKronecker (fun _ : Fin n => singleMarginal cutAB) := by
  rw [sqrtFactor, conjTranspose_sum_smul _ conjTranspose_levelProjection,
    sum_smul_mul_sum_smul _ levelProjection_mul, piKronecker_singleMarginal]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (levelWeights_nonneg J)]

theorem keptFactor_mul_eq_typicalPart :
    keptFactor (n := n) * (keptFactor (n := n))ᴴ = typicalPart n ∧
      (sqrtFactor (n := n))ᴴ * keptFactor (n := n) = typicalPart n := by
  refine ⟨?_, ?_⟩
  on_goal 2 => rw [sqrtFactor]
  all_goals
    rw [keptFactor, conjTranspose_sum_smul _ conjTranspose_levelProjection,
      sum_smul_mul_sum_smul _ levelProjection_mul, typicalPart]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [← Complex.ofReal_mul, keptWeight]
    split_ifs
    · rw [Real.mul_self_sqrt (levelWeights_nonneg J)]
    · rw [mul_zero]

theorem removedWeight_le {ε : ℝ} (hε : 0 < ε)
    (hn : 2000000 * Real.log 3 ^ 2 * Real.log (2 / ε ^ 2) ≤ n) :
    removedWeight n ≤ ε ^ 2 / 2 := by
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h3' : Real.log 3 ≠ 0 := h3.ne'
  have ht : 0 ≤ 1 / (2000 * Real.log 3) := by positivity
  have h1 := sum_removed_le (n := n) ht
  have h2 : Real.exp (-(2 * (1 / (2000 * Real.log 3)) ^ 2 * n)) ≤ ε ^ 2 / 2 := by
    have hpos : 0 < ε ^ 2 / 2 := by positivity
    rw [← Real.exp_log hpos]
    apply Real.exp_le_exp.mpr
    have e : Real.log (ε ^ 2 / 2) = -Real.log (2 / ε ^ 2) := by
      rw [← Real.log_inv, inv_div]
    rw [e, neg_le_neg_iff]
    have e2 : 2 * (1 / (2000 * Real.log 3)) ^ 2 * (n : ℝ) =
        (n : ℝ) / (2000000 * Real.log 3 ^ 2) := by
      field_simp
      ring
    rw [e2, le_div_iff₀ (by positivity)]
    calc Real.log (2 / ε ^ 2) * (2000000 * Real.log 3 ^ 2)
        = 2000000 * Real.log 3 ^ 2 * Real.log (2 / ε ^ 2) := mul_comm _ _
      _ ≤ (n : ℝ) := hn
  unfold removedWeight
  unfold typicalThreshold
  exact h1.trans h2

end Typical

end B0085
