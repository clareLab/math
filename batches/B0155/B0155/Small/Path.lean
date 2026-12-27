module

public import B0155.Small.Complete
public import Mathlib.Combinatorics.SimpleGraph.Hasse

@[expose] public section

namespace B0155

open Matrix Finset SimpleGraph

noncomputable section

abbrev pathThreeRates : Matrix (Fin 3) (Fin 3) ℝ := unitRates (pathGraph 3)

def pathFirstEigenvector : Fin 3 → ℤ := ![1, 0, -1]

def pathSecondEigenvector : Fin 3 → ℤ := ![1, -2, 1]

def pathEndpointFunction (x : Fin 3 → Fin 3) : ℤ :=
  pathFirstEigenvector (x 0) - pathFirstEigenvector (x 2)

def pathCorrelationFunction (x : Fin 3 → Fin 3) : ℤ :=
  (∑ i, pathSecondEigenvector i * pathSecondEigenvector (x i)) / 3

def pathInterchangeFunction : Fin 4 → (Fin 3 → Fin 3) → ℤ :=
  ![fun _ => 1, pathEndpointFunction, pathCorrelationFunction, permutationSign]

def pathInterchangeEigenvalue : Fin 4 → ℤ := ![0, 1, 3, 4]

theorem pathInterchangeFunction_eigen : ∀ j : Fin 4, ∀ g : Fin 3 → Fin 3,
    Function.Injective g → ∑ a : Fin 3, ∑ b : Fin 3,
      (if a < b ∧ (pathGraph 3).Adj a b then pathInterchangeFunction j g -
        pathInterchangeFunction j (Equiv.swap a b ∘ g) else 0) =
      pathInterchangeEigenvalue j * pathInterchangeFunction j g := by
  decide +kernel

theorem pathInterchangeFunction_sum : ∀ g : Fin 3 → Fin 3, Function.Injective g →
    ∑ j, pathInterchangeFunction j g = if g = id then 6 else 0 := by
  decide +kernel

theorem exp_neg_three_mul_eq_pow (t : ℝ) : Real.exp (-(3 * t)) = Real.exp (-t) ^ 3 := by
  rw [← Real.exp_nat_mul]
  ring_nf

theorem exp_neg_four_mul_eq_pow (t : ℝ) : Real.exp (-(4 * t)) = Real.exp (-t) ^ 4 := by
  rw [← Real.exp_nat_mul]
  ring_nf

theorem pathThree_interchange_row (t : ℝ) (y : Fin 3 ↪ Fin 3) :
    transitionMatrix (generator (interchangeRates 3 pathThreeRates)) t
        (Function.Embedding.refl _) y =
      (1 + (Real.exp (-t) * (pathEndpointFunction y : ℝ) +
        Real.exp (-t) ^ 3 * (pathCorrelationFunction y : ℝ) +
          Real.exp (-t) ^ 4 * (permutationSign y : ℝ))) / 6 := by
  rw [transitionMatrix_interchange_unitRates_apply (pathGraph 3) pathInterchangeFunction
    pathInterchangeEigenvalue (N := 6) (by norm_num) _ id rfl
    pathInterchangeFunction_eigen pathInterchangeFunction_sum t y, Fin.sum_univ_four]
  simp [pathInterchangeFunction, pathInterchangeEigenvalue, exp_neg_three_mul_eq_pow,
    exp_neg_four_mul_eq_pow]
  ring

theorem pathThree_interchange_multiset :
    (univ.filter Function.Injective : Finset (Fin 3 → Fin 3)).val.map
        (fun x => (pathEndpointFunction x, pathCorrelationFunction x, permutationSign x)) =
      Multiset.replicate 1 (2, 2, 1) + Multiset.replicate 2 (1, -1, -1) +
        Multiset.replicate 1 (-2, 2, -1) + Multiset.replicate 2 (-1, -1, 1) := by
  decide +kernel

def pathDensityTerm (a : ℝ) (c : ℤ × ℤ × ℤ) : ℝ := |a * c.1 + a ^ 3 * c.2.1 + a ^ 4 * c.2.2|

theorem pathThree_interchange_distance {t : ℝ} (ht : 0 ≤ t) :
    worstCaseDistance (generator (interchangeRates 3 pathThreeRates)) t =
      (6 * Real.exp (-t) + 2 * Real.exp (-t) ^ 3 +
        2 * |Real.exp (-t) - Real.exp (-t) ^ 3 - Real.exp (-t) ^ 4|) / 12 := by
  rw [worstCaseDistance_interchange]
  unfold totalVariation
  have hc : Fintype.card (Fin 3 ↪ Fin 3) = 6 := by
    rw [Fintype.card_embedding_eq]
    rfl
  have key : ∀ X : ℝ, |(1 + X) / 6 - 1 / ((6 : ℕ) : ℝ)| = |X| / 6 := fun X => by
    rw [show (1 + X) / 6 - 1 / ((6 : ℕ) : ℝ) = X / 6 by push_cast; ring, abs_div]
    norm_num
  have hterm : ∀ y : Fin 3 ↪ Fin 3,
      |transitionMatrix (generator (interchangeRates 3 pathThreeRates)) t
          (Function.Embedding.refl _) y - 1 / (Fintype.card (Fin 3 ↪ Fin 3) : ℝ)| =
        pathDensityTerm (Real.exp (-t))
          (pathEndpointFunction y, pathCorrelationFunction y, permutationSign y) / 6 := by
    intro y
    rw [pathThree_interchange_row, hc, key]
    rfl
  simp only [hterm, ← Finset.sum_div]
  have hsum : ∑ y : Fin 3 ↪ Fin 3, pathDensityTerm (Real.exp (-t))
        (pathEndpointFunction y, pathCorrelationFunction y, permutationSign y) =
      (((univ.filter Function.Injective : Finset (Fin 3 → Fin 3)).val.map
        (fun x => (pathEndpointFunction x, pathCorrelationFunction x, permutationSign x))).map
          (pathDensityTerm (Real.exp (-t)))).sum := by
    rw [sum_embedding_eq_sum_filter_injective
      (fun g : Fin 3 → Fin 3 => pathDensityTerm (Real.exp (-t))
        (pathEndpointFunction g, pathCorrelationFunction g, permutationSign g)), Multiset.map_map]
    rfl
  rw [hsum, pathThree_interchange_multiset]
  simp only [Multiset.map_add, Multiset.map_replicate, Multiset.sum_add, Multiset.sum_replicate,
    nsmul_eq_mul]
  set a := Real.exp (-t)
  have ha : 0 < a := Real.exp_pos _
  have ha1 : a ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have ha3 : a ^ 3 ≤ a := by nlinarith [pow_pos ha 2]
  have ha4 : a ^ 4 ≤ a := by nlinarith [pow_pos ha 3]
  have e1 : pathDensityTerm a (2, 2, 1) = 2 * a + 2 * a ^ 3 + a ^ 4 := by
    unfold pathDensityTerm
    push_cast
    rw [abs_of_pos (by positivity)]
    ring
  have e2 : pathDensityTerm a (1, -1, -1) = |a - a ^ 3 - a ^ 4| := by
    unfold pathDensityTerm
    push_cast
    congr 1
    ring
  have e3 : pathDensityTerm a (-2, 2, -1) = 2 * a - 2 * a ^ 3 + a ^ 4 := by
    unfold pathDensityTerm
    push_cast
    rw [abs_of_nonpos (by nlinarith [pow_pos ha 4])]
    ring
  have e4 : pathDensityTerm a (-1, -1, 1) = a + a ^ 3 - a ^ 4 := by
    unfold pathDensityTerm
    push_cast
    rw [abs_of_nonpos (by nlinarith [pow_pos ha 3])]
    ring
  rw [e1, e2, e3, e4]
  push_cast
  ring

def pathWalkTable (a j b : Fin 3) : ℤ :=
  ![2, 3 * pathFirstEigenvector a * pathFirstEigenvector b,
    pathSecondEigenvector a * pathSecondEigenvector b] j

def pathWalkEigenvalue : Fin 3 → ℤ := ![0, 1, 3]

theorem pathWalkTable_eigen : ∀ a j i : Fin 3,
    ∑ r, (if (pathGraph 3).Adj i r then pathWalkTable a j i - pathWalkTable a j r else 0) =
      pathWalkEigenvalue j * pathWalkTable a j i := by
  decide +kernel

theorem pathWalkTable_sum : ∀ a b : Fin 3,
    ∑ j, pathWalkTable a j b = if b = a then 6 else 0 := by
  decide +kernel

def pathWalkDensity (a : ℝ) (x b : Fin 3) : ℝ :=
  (2 + 3 * a * (pathFirstEigenvector x * pathFirstEigenvector b : ℤ) +
    a ^ 3 * (pathSecondEigenvector x * pathSecondEigenvector b : ℤ)) / 6

theorem pathThree_walk_row (k : ℕ) (t : ℝ) (x y : Fin k → Fin 3) :
    transitionMatrix (generator (independentWalksRates k pathThreeRates)) t x y =
      ∏ ν, pathWalkDensity (Real.exp (-t)) (x ν) (y ν) := by
  rw [transitionMatrix_independentWalks_unitRates_apply (pathGraph 3) pathWalkTable
    pathWalkEigenvalue (N := 6) (by norm_num) pathWalkTable_eigen pathWalkTable_sum t x y]
  refine Finset.prod_congr rfl fun ν _ => ?_
  rw [Fin.sum_univ_three]
  simp [pathWalkTable, pathWalkEigenvalue, pathWalkDensity, exp_neg_three_mul_eq_pow]
  ring

def pathFirstTest (y : Fin 3 → Fin 3) : ℝ :=
  if 0 < ∑ ν, pathFirstEigenvector (y ν) then 1 else -1

def pathSecondTest (y : Fin 3 → Fin 3) : ℝ :=
  if 2 ≤ ∑ ν, pathFirstEigenvector (y ν) then 1 else -1

def pathFirstValue (a : ℝ) : ℝ :=
  (45 / 2 * a + 27 / 4 * a ^ 2 - 21 / 4 * a ^ 3 - 9 / 2 * a ^ 4 - 27 / 4 * a ^ 5 +
    3 / 4 * a ^ 6 + 9 / 4 * a ^ 7 + 5 / 4 * a ^ 9) / 27

def pathSecondValue (a : ℝ) : ℝ :=
  (27 / 2 * a + 27 / 2 * a ^ 2 + 39 / 8 * a ^ 3 - 27 / 8 * a ^ 5 - 3 / 2 * a ^ 6 -
    27 / 8 * a ^ 7 - 5 / 8 * a ^ 9) / 27

theorem pathFirstTest_sum (a : ℝ) :
    ∑ y : Fin 3 → Fin 3, (∏ ν, pathWalkDensity a 0 (y ν) - 1 / 27) * pathFirstTest y =
      2 * pathFirstValue a := by
  rw [sum_fun_fin_three]
  simp [Fin.sum_univ_three, Fin.prod_univ_three, pathFirstTest, pathWalkDensity,
    pathFirstEigenvector, pathSecondEigenvector, pathFirstValue]
  ring

theorem pathSecondTest_sum (a : ℝ) :
    ∑ y : Fin 3 → Fin 3, (∏ ν, pathWalkDensity a 0 (y ν) - 1 / 27) * pathSecondTest y =
      2 * pathSecondValue a := by
  rw [sum_fun_fin_three]
  simp [Fin.sum_univ_three, Fin.prod_univ_three, pathSecondTest, pathWalkDensity,
    pathFirstEigenvector, pathSecondEigenvector, pathSecondValue]
  ring

theorem pathThree_walk_ge (t : ℝ) (H : (Fin 3 → Fin 3) → ℝ) (hH : ∀ y, |H y| ≤ 1) :
    (∑ y : Fin 3 → Fin 3, (∏ ν, pathWalkDensity (Real.exp (-t)) 0 (y ν) - 1 / 27) * H y) / 2 ≤
      worstCaseDistance (generator (independentWalksRates 3 pathThreeRates)) t := by
  refine le_trans ?_ (totalVariation_le_worstCaseDistance _ t 0)
  have hc : (Fintype.card (Fin 3 → Fin 3) : ℝ) = 27 := by
    rw [Fintype.card_fun, Fintype.card_fin]
    norm_num
  refine le_trans (le_of_eq ?_) (totalVariation_ge_of_abs_le_one _ _ H hH)
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [pathThree_walk_row, hc]
  rfl

theorem pathFirstTest_abs (y : Fin 3 → Fin 3) : |pathFirstTest y| ≤ 1 := by
  unfold pathFirstTest
  split_ifs <;> norm_num

theorem pathSecondTest_abs (y : Fin 3 → Fin 3) : |pathSecondTest y| ≤ 1 := by
  unfold pathSecondTest
  split_ifs <;> norm_num

theorem pathFirstValue_gt {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    (8 * a - 2 * a ^ 4) / 12 < pathFirstValue a := by
  have hb : 0 ≤ 1 - a := by linarith
  have key : 9 / 2 + 27 / 4 * a - 21 / 4 * a ^ 2 - 27 / 4 * a ^ 4 + 3 / 4 * a ^ 5 +
      9 / 4 * a ^ 6 + 5 / 4 * a ^ 8 - 7 / 2 =
      1 * (a ^ 0 * (1 - a) ^ 8) + 59 / 4 * (a ^ 1 * (1 - a) ^ 7) + 70 * (a ^ 2 * (1 - a) ^ 6) +
        665 / 4 * (a ^ 3 * (1 - a) ^ 5) + 883 / 4 * (a ^ 4 * (1 - a) ^ 4) +
        161 * (a ^ 5 * (1 - a) ^ 3) + 55 * (a ^ 6 * (1 - a) ^ 2) +
        7 / 2 * (a ^ 7 * (1 - a) ^ 1) := by ring
  have h0 := mul_nonneg (pow_nonneg ha.le 0) (pow_nonneg hb 8)
  have h1 := mul_nonneg (pow_nonneg ha.le 1) (pow_nonneg hb 7)
  have h2 := mul_nonneg (pow_nonneg ha.le 2) (pow_nonneg hb 6)
  have h3 := mul_nonneg (pow_nonneg ha.le 3) (pow_nonneg hb 5)
  have h4 := mul_nonneg (pow_nonneg ha.le 4) (pow_nonneg hb 4)
  have h5 := mul_nonneg (pow_nonneg ha.le 5) (pow_nonneg hb 3)
  have h6 := mul_nonneg (pow_nonneg ha.le 6) (pow_nonneg hb 2)
  have h7 := mul_nonneg (pow_nonneg ha.le 7) (pow_nonneg hb 1)
  have hP : 0 < 9 / 2 + 27 / 4 * a - 21 / 4 * a ^ 2 - 27 / 4 * a ^ 4 + 3 / 4 * a ^ 5 +
      9 / 4 * a ^ 6 + 5 / 4 * a ^ 8 := by linarith
  have hprod := mul_pos ha hP
  unfold pathFirstValue
  nlinarith [hprod]

theorem pathSecondValue_gt {a : ℝ} (ha : 3 / 4 ≤ a) (ha1 : a ≤ 1) :
    (4 * a + 4 * a ^ 3 + 2 * a ^ 4) / 12 < pathSecondValue a := by
  have hs : 0 ≤ 4 * a - 3 := by linarith
  have hr : 0 ≤ 4 - 4 * a := by linarith
  have key : 27 / 2 * a + 27 / 2 * a ^ 2 + 39 / 8 * a ^ 3 - 27 / 8 * a ^ 5 - 3 / 2 * a ^ 6 -
      27 / 8 * a ^ 7 - 5 / 8 * a ^ 9 - 9 / 4 * (4 * a + 4 * a ^ 3 + 2 * a ^ 4) - 1 / 2 =
      12036353 / 2097152 * ((4 * a - 3) ^ 0 * (4 - 4 * a) ^ 9) +
        26813403 / 524288 * ((4 * a - 3) ^ 1 * (4 - 4 * a) ^ 8) +
        26117811 / 131072 * ((4 * a - 3) ^ 2 * (4 - 4 * a) ^ 7) +
        14531283 / 32768 * ((4 * a - 3) ^ 3 * (4 - 4 * a) ^ 6) +
        631467 / 1024 * ((4 * a - 3) ^ 4 * (4 - 4 * a) ^ 5) +
        561933 / 1024 * ((4 * a - 3) ^ 5 * (4 - 4 * a) ^ 4) +
        39069 / 128 * ((4 * a - 3) ^ 6 * (4 - 4 * a) ^ 3) +
        3105 / 32 * ((4 * a - 3) ^ 7 * (4 - 4 * a) ^ 2) +
        27 / 2 * ((4 * a - 3) ^ 8 * (4 - 4 * a) ^ 1) := by ring
  have h0 := mul_nonneg (pow_nonneg hs 0) (pow_nonneg hr 9)
  have h1 := mul_nonneg (pow_nonneg hs 1) (pow_nonneg hr 8)
  have h2 := mul_nonneg (pow_nonneg hs 2) (pow_nonneg hr 7)
  have h3 := mul_nonneg (pow_nonneg hs 3) (pow_nonneg hr 6)
  have h4 := mul_nonneg (pow_nonneg hs 4) (pow_nonneg hr 5)
  have h5 := mul_nonneg (pow_nonneg hs 5) (pow_nonneg hr 4)
  have h6 := mul_nonneg (pow_nonneg hs 6) (pow_nonneg hr 3)
  have h7 := mul_nonneg (pow_nonneg hs 7) (pow_nonneg hr 2)
  have h8 := mul_nonneg (pow_nonneg hs 8) (pow_nonneg hr 1)
  unfold pathSecondValue
  linarith

theorem pathThree_lt {t : ℝ} (ht : 0 ≤ t) :
    worstCaseDistance (generator (interchangeRates 3 pathThreeRates)) t <
      worstCaseDistance (generator (independentWalksRates 3 pathThreeRates)) t := by
  have h1 := pathThree_walk_ge t pathFirstTest pathFirstTest_abs
  have h2 := pathThree_walk_ge t pathSecondTest pathSecondTest_abs
  rw [pathFirstTest_sum] at h1
  rw [pathSecondTest_sum] at h2
  rw [pathThree_interchange_distance ht]
  set a := Real.exp (-t)
  have ha : 0 < a := Real.exp_pos _
  have ha1 : a ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  rcases le_or_gt 0 (a - a ^ 3 - a ^ 4) with h | h
  · rw [abs_of_nonneg h]
    have := pathFirstValue_gt ha ha1
    linarith
  · rw [abs_of_neg h]
    have ha34 : 3 / 4 ≤ a := by
      by_contra hc
      push Not at hc
      have hq : 1 < a ^ 2 + a ^ 3 := by nlinarith
      nlinarith [pow_pos ha 2]
    have := pathSecondValue_gt ha34 ha1
    linarith

theorem abs_pathWalkDensity_sub_le {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (x b : Fin 3) :
    |3 * pathWalkDensity a x b - 1| ≤ 4 * a := by
  have hψ : ∀ x b : Fin 3, |((pathFirstEigenvector x * pathFirstEigenvector b : ℤ) : ℝ)| ≤ 1 := by
    intro x b
    have h : |pathFirstEigenvector x * pathFirstEigenvector b| ≤ 1 := by
      revert x b
      decide
    exact_mod_cast h
  have hχ : ∀ x b : Fin 3,
      |((pathSecondEigenvector x * pathSecondEigenvector b : ℤ) : ℝ)| ≤ 4 := by
    intro x b
    have h : |pathSecondEigenvector x * pathSecondEigenvector b| ≤ 4 := by
      revert x b
      decide
    exact_mod_cast h
  have e : 3 * pathWalkDensity a x b - 1 =
      (3 * a * (pathFirstEigenvector x * pathFirstEigenvector b : ℤ) +
        a ^ 3 * (pathSecondEigenvector x * pathSecondEigenvector b : ℤ)) / 2 := by
    unfold pathWalkDensity
    ring
  rw [e, abs_div, abs_two]
  have ha3 : a ^ 3 ≤ a := by nlinarith [pow_nonneg ha 2]
  calc |3 * a * ((pathFirstEigenvector x * pathFirstEigenvector b : ℤ) : ℝ) +
        a ^ 3 * ((pathSecondEigenvector x * pathSecondEigenvector b : ℤ) : ℝ)| / 2
      ≤ (3 * a * 1 + a ^ 3 * 4) / 2 := by
        refine div_le_div_of_nonneg_right ((abs_add_le _ _).trans ?_) (by norm_num)
        rw [abs_mul (3 * a), abs_mul (a ^ 3), abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3 * a),
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ a ^ 3)]
        gcongr
        · exact hψ x b
        · exact hχ x b
    _ ≤ 4 * a := by linarith

theorem pathThree_walk_le {t : ℝ} (ht : 0 ≤ t) :
    worstCaseDistance (generator (independentWalksRates 3 pathThreeRates)) t ≤
      62 * Real.exp (-t) := by
  set a := Real.exp (-t)
  have ha : 0 < a := Real.exp_pos _
  have ha1 : a ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  refine worstCaseDistance_le (by positivity) fun x => ?_
  have hc : (Fintype.card (Fin 3 → Fin 3) : ℝ) = 27 := by
    rw [Fintype.card_fun, Fintype.card_fin]
    norm_num
  have hδ : ∀ y : Fin 3 → Fin 3,
      |27 * transitionMatrix (generator (independentWalksRates 3 pathThreeRates)) t x y - 1| ≤
        (1 + 4 * a) ^ 3 - 1 := by
    intro y
    rw [pathThree_walk_row]
    have e : 27 * ∏ ν, pathWalkDensity a (x ν) (y ν) =
        ∏ ν, (1 + (3 * pathWalkDensity a (x ν) (y ν) - 1)) := by
      rw [show (27 : ℝ) = ∏ _ν : Fin 3, (3 : ℝ) by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; norm_num,
        ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun ν _ => by ring
    rw [e]
    refine (abs_prod_one_add_sub_one_le _ _).trans ?_
    have hprod : ∏ ν : Fin 3, (1 + |3 * pathWalkDensity a (x ν) (y ν) - 1|) ≤
        ∏ _ν : Fin 3, (1 + 4 * a) :=
      Finset.prod_le_prod₀ (fun ν _ => by positivity) fun ν _ => by
        linarith [abs_pathWalkDensity_sub_le ha.le ha1 (x ν) (y ν)]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod
    linarith
  have h := totalVariation_le_of_abs_sub_le
    (transitionMatrix (generator (independentWalksRates 3 pathThreeRates)) t x)
    (by norm_num : (0 : ℝ) < 27) hδ
  rw [show (fun _ : Fin 3 → Fin 3 => 1 / (Fintype.card (Fin 3 → Fin 3) : ℝ)) =
    fun _ => 1 / (27 : ℝ) by rw [hc]]
  refine h.trans ?_
  rw [hc]
  nlinarith [pow_pos ha 2, pow_pos ha 3]

end

end B0155
