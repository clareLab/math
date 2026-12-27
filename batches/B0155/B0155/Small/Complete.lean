module

public import B0155.Chain.Eigenfunction
public import B0155.Small.CycleFour

@[expose] public section

namespace B0155

open Matrix Finset SimpleGraph

noncomputable section

def indicatorZero {n : ℕ} [NeZero n] (b : Fin n) : ℕ := if b = 0 then 1 else 0

def indicatorNonzero {n : ℕ} [NeZero n] (b : Fin n) : ℕ := if b = 0 then 0 else 1

def powerTerm (A B : ℝ) (p : ℕ × ℕ) : ℝ := |A ^ p.1 * B ^ p.2 - 1|

def completeTwoSign (x : Fin 2 → Fin 2) : ℤ := if x 0 = 0 then 1 else -1

def completeTwoInterchangeFunction : Fin 2 → (Fin 2 → Fin 2) → ℤ :=
  ![fun _ => 1, completeTwoSign]

def completeTwoInterchangeEigenvalue : Fin 2 → ℤ := ![0, 2]

theorem completeTwoInterchangeFunction_eigen : ∀ j : Fin 2, ∀ g : Fin 2 → Fin 2,
    Function.Injective g → ∑ a : Fin 2, ∑ b : Fin 2,
      (if a < b ∧ (⊤ : SimpleGraph (Fin 2)).Adj a b then completeTwoInterchangeFunction j g -
        completeTwoInterchangeFunction j (Equiv.swap a b ∘ g) else 0) =
      completeTwoInterchangeEigenvalue j * completeTwoInterchangeFunction j g := by
  decide +kernel

theorem completeTwoInterchangeFunction_sum : ∀ g : Fin 2 → Fin 2, Function.Injective g →
    ∑ j, completeTwoInterchangeFunction j g = if g = id then 2 else 0 := by
  decide +kernel

abbrev completeTwoRates : Matrix (Fin 2) (Fin 2) ℝ := unitRates (⊤ : SimpleGraph (Fin 2))

abbrev completeThreeRates : Matrix (Fin 3) (Fin 3) ℝ := unitRates (⊤ : SimpleGraph (Fin 3))

theorem completeTwo_interchange_row (t : ℝ) (y : Fin 2 ↪ Fin 2) :
    transitionMatrix (generator (interchangeRates 2 completeTwoRates)) t
        (Function.Embedding.refl _) y =
      (1 + Real.exp (-2 * t) * (completeTwoSign y : ℝ)) / 2 := by
  rw [transitionMatrix_interchange_unitRates_apply ⊤ completeTwoInterchangeFunction
    completeTwoInterchangeEigenvalue (N := 2) (by norm_num) _ id rfl
    completeTwoInterchangeFunction_eigen completeTwoInterchangeFunction_sum t y,
    Fin.sum_univ_two]
  simp [completeTwoInterchangeFunction, completeTwoInterchangeEigenvalue]

theorem completeTwo_interchange_distance (t : ℝ) :
    worstCaseDistance (generator (interchangeRates 2 completeTwoRates)) t =
      Real.exp (-2 * t) / 2 := by
  have hc : Fintype.card (Fin 2 ↪ Fin 2) = 2 := by
    rw [Fintype.card_embedding_eq]
    rfl
  rw [worstCaseDistance_interchange, hc]
  unfold totalVariation
  have hterm : ∀ y : Fin 2 ↪ Fin 2,
      |transitionMatrix (generator (interchangeRates 2 completeTwoRates)) t
          (Function.Embedding.refl _) y - 1 / ((2 : ℕ) : ℝ)| =
        Real.exp (-2 * t) / 2 := by
    intro y
    rw [completeTwo_interchange_row]
    have h1 : |(completeTwoSign y : ℝ)| = 1 := by
      unfold completeTwoSign
      split_ifs <;> simp
    rw [show (1 + Real.exp (-2 * t) * (completeTwoSign y : ℝ)) / 2 - 1 / ((2 : ℕ) : ℝ) =
        Real.exp (-2 * t) * (completeTwoSign y : ℝ) / 2 by push_cast; ring, abs_div, abs_mul, h1,
      abs_of_pos (Real.exp_pos _)]
    norm_num
  simp only [hterm, Finset.sum_const, Finset.card_univ, hc, nsmul_eq_mul]
  push_cast
  ring

def completeWalkTable (n : ℕ) (a : Fin n) (j : Fin 2) (b : Fin n) : ℤ :=
  if j = 0 then 1 else if a = b then (n : ℤ) - 1 else -1

theorem completeTwoWalkTable_eigen : ∀ a : Fin 2, ∀ j : Fin 2, ∀ i : Fin 2,
    ∑ r, (if (⊤ : SimpleGraph (Fin 2)).Adj i r then
      completeWalkTable 2 a j i - completeWalkTable 2 a j r else 0) =
      completeTwoInterchangeEigenvalue j * completeWalkTable 2 a j i := by
  decide +kernel

theorem completeTwoWalkTable_sum : ∀ a b : Fin 2,
    ∑ j, completeWalkTable 2 a j b = if b = a then 2 else 0 := by
  decide +kernel

theorem completeTwo_walk_row (k : ℕ) (t : ℝ) (y : Fin k → Fin 2) :
    transitionMatrix (generator (independentWalksRates k completeTwoRates)) t 0 y =
      (∏ ν, (1 + Real.exp (-2 * t)) ^ indicatorZero (y ν) *
        (1 - Real.exp (-2 * t)) ^ indicatorNonzero (y ν)) / ((2 : ℕ) : ℝ) ^ k := by
  rw [transitionMatrix_independentWalks_unitRates_apply ⊤ (completeWalkTable 2)
    completeTwoInterchangeEigenvalue (N := 2) (by norm_num) completeTwoWalkTable_eigen
    completeTwoWalkTable_sum t 0 y, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  push_cast
  congr 1
  refine Finset.prod_congr rfl fun ν _ => ?_
  rw [Fin.sum_univ_two]
  generalize y ν = b
  fin_cases b <;>
    simp [completeWalkTable, completeTwoInterchangeEigenvalue, indicatorZero, indicatorNonzero]
  ring

theorem completeTwo_walk_multiset :
    (Finset.univ : Finset (Fin 2 → Fin 2)).val.map
        (fun y => (∑ ν, indicatorZero (y ν), ∑ ν, indicatorNonzero (y ν))) =
      Multiset.replicate 1 (0, 2) + Multiset.replicate 2 (1, 1) + Multiset.replicate 1 (2, 0) := by
  decide +kernel

theorem completeTwo_walk_distance {t : ℝ} (ht : 0 ≤ t) :
    worstCaseDistance (generator (independentWalksRates 2 completeTwoRates)) t =
      Real.exp (-2 * t) / 2 + Real.exp (-2 * t) ^ 2 / 4 := by
  rw [worstCaseDistance_independentWalks_unitRates ⊤ (by decide),
    totalVariation_of_agreement (by norm_num) _ (1 + Real.exp (-2 * t)) (1 - Real.exp (-2 * t))
      indicatorZero indicatorNonzero (completeTwo_walk_row 2 t)]
  have hsum : ∑ y : Fin 2 → Fin 2, |(1 + Real.exp (-2 * t)) ^ (∑ ν, indicatorZero (y ν)) *
        (1 - Real.exp (-2 * t)) ^ (∑ ν, indicatorNonzero (y ν)) - 1| =
      (((Finset.univ : Finset (Fin 2 → Fin 2)).val.map
        (fun y => (∑ ν, indicatorZero (y ν), ∑ ν, indicatorNonzero (y ν)))).map
          (walkTerm (Real.exp (-2 * t)))).sum := by
    rw [Multiset.map_map]
    rfl
  rw [hsum, completeTwo_walk_multiset]
  simp only [Multiset.map_add, Multiset.map_replicate, Multiset.sum_add, Multiset.sum_replicate,
    nsmul_eq_mul]
  set u := Real.exp (-2 * t)
  have hu : 0 < u := Real.exp_pos _
  have hu1 : u ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h2 : 1 < (1 + u) ^ 2 * (1 - u) ^ 0 := by nlinarith
  rw [walkTerm_of_le hu.le hu1 (by norm_num : 0 ≤ 2),
    walkTerm_of_le hu.le hu1 (by norm_num : 1 ≤ 1), walkTerm_of_one_lt h2]
  push_cast
  ring

theorem completeTwo_lt {t : ℝ} (ht : 0 ≤ t) :
    worstCaseDistance (generator (interchangeRates 2 completeTwoRates)) t <
      worstCaseDistance (generator (independentWalksRates 2 completeTwoRates)) t := by
  rw [completeTwo_interchange_distance, completeTwo_walk_distance ht]
  have := pow_pos (Real.exp_pos (-2 * t)) 2
  linarith

theorem completeTwo_walk_le {t : ℝ} (ht : 0 ≤ t) :
    worstCaseDistance (generator (independentWalksRates 2 completeTwoRates)) t ≤
      Real.exp (-2 * t) := by
  rw [completeTwo_walk_distance ht]
  have hu := Real.exp_pos (-2 * t)
  have hu1 : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  nlinarith

def permutationSign (x : Fin 3 → Fin 3) : ℤ :=
  (-1) ^ ((if x 1 < x 0 then 1 else 0) + (if x 2 < x 0 then 1 else 0) +
    (if x 2 < x 1 then 1 else 0) : ℕ)

def fixedPointCount (x : Fin 3 → Fin 3) : ℤ := ∑ i, if x i = i then 1 else 0

def completeThreeFixedFunction (x : Fin 3 → Fin 3) : ℤ := 2 * fixedPointCount x - 2

def completeThreeInterchangeFunction : Fin 3 → (Fin 3 → Fin 3) → ℤ :=
  ![fun _ => 1, completeThreeFixedFunction, permutationSign]

def completeThreeInterchangeEigenvalue : Fin 3 → ℤ := ![0, 3, 6]

theorem completeThreeInterchangeFunction_eigen : ∀ j : Fin 3, ∀ g : Fin 3 → Fin 3,
    Function.Injective g → ∑ a : Fin 3, ∑ b : Fin 3,
      (if a < b ∧ (⊤ : SimpleGraph (Fin 3)).Adj a b then completeThreeInterchangeFunction j g -
        completeThreeInterchangeFunction j (Equiv.swap a b ∘ g) else 0) =
      completeThreeInterchangeEigenvalue j * completeThreeInterchangeFunction j g := by
  decide +kernel

theorem completeThreeInterchangeFunction_sum : ∀ g : Fin 3 → Fin 3, Function.Injective g →
    ∑ j, completeThreeInterchangeFunction j g = if g = id then 6 else 0 := by
  decide +kernel

theorem exp_neg_six_mul_eq_sq (t : ℝ) : Real.exp (-6 * t) = Real.exp (-3 * t) ^ 2 := by
  rw [← Real.exp_nat_mul]
  ring_nf

theorem completeThree_interchange_row (t : ℝ) (y : Fin 3 ↪ Fin 3) :
    transitionMatrix (generator (interchangeRates 3 completeThreeRates)) t
        (Function.Embedding.refl _) y =
      (1 + (Real.exp (-3 * t) * (completeThreeFixedFunction y : ℝ) +
        Real.exp (-6 * t) * (permutationSign y : ℝ))) / 6 := by
  rw [transitionMatrix_interchange_unitRates_apply ⊤ completeThreeInterchangeFunction
    completeThreeInterchangeEigenvalue (N := 6) (by norm_num) _ id rfl
    completeThreeInterchangeFunction_eigen completeThreeInterchangeFunction_sum t y,
    Fin.sum_univ_three]
  simp [completeThreeInterchangeFunction, completeThreeInterchangeEigenvalue]
  ring

theorem completeThree_interchange_multiset :
    (univ.filter Function.Injective : Finset (Fin 3 → Fin 3)).val.map
        (fun x => (completeThreeFixedFunction x, permutationSign x)) =
      Multiset.replicate 1 (4, 1) + Multiset.replicate 3 (0, -1) +
        Multiset.replicate 2 (-2, 1) := by
  decide +kernel

def completeThreeDensityTerm (v : ℝ) (c : ℤ × ℤ) : ℝ := |v * c.1 + v ^ 2 * c.2|

theorem completeThree_interchange_distance {t : ℝ} (ht : 0 ≤ t) :
    worstCaseDistance (generator (interchangeRates 3 completeThreeRates)) t =
      2 / 3 * Real.exp (-3 * t) + Real.exp (-3 * t) ^ 2 / 6 := by
  rw [worstCaseDistance_interchange]
  unfold totalVariation
  have hc : Fintype.card (Fin 3 ↪ Fin 3) = 6 := by
    rw [Fintype.card_embedding_eq]
    rfl
  have key : ∀ X : ℝ, |(1 + X) / 6 - 1 / ((6 : ℕ) : ℝ)| = |X| / 6 := fun X => by
    rw [show (1 + X) / 6 - 1 / ((6 : ℕ) : ℝ) = X / 6 by push_cast; ring, abs_div]
    norm_num
  have hterm : ∀ y : Fin 3 ↪ Fin 3,
      |transitionMatrix (generator (interchangeRates 3 completeThreeRates)) t
          (Function.Embedding.refl _) y - 1 / (Fintype.card (Fin 3 ↪ Fin 3) : ℝ)| =
        completeThreeDensityTerm (Real.exp (-3 * t))
          (completeThreeFixedFunction y, permutationSign y) / 6 := by
    intro y
    rw [completeThree_interchange_row, hc, key, exp_neg_six_mul_eq_sq]
    rfl
  simp only [hterm, ← Finset.sum_div]
  have hsum : ∑ y : Fin 3 ↪ Fin 3, completeThreeDensityTerm (Real.exp (-3 * t))
        (completeThreeFixedFunction y, permutationSign y) =
      (((univ.filter Function.Injective : Finset (Fin 3 → Fin 3)).val.map
        (fun x => (completeThreeFixedFunction x, permutationSign x))).map
          (completeThreeDensityTerm (Real.exp (-3 * t)))).sum := by
    rw [sum_embedding_eq_sum_filter_injective
      (fun g : Fin 3 → Fin 3 => completeThreeDensityTerm (Real.exp (-3 * t))
        (completeThreeFixedFunction g, permutationSign g)), Multiset.map_map]
    rfl
  rw [hsum, completeThree_interchange_multiset]
  simp only [Multiset.map_add, Multiset.map_replicate, Multiset.sum_add, Multiset.sum_replicate,
    nsmul_eq_mul]
  set v := Real.exp (-3 * t)
  have hv : 0 < v := Real.exp_pos _
  have hv1 : v ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have e1 : completeThreeDensityTerm v (4, 1) = 4 * v + v ^ 2 := by
    unfold completeThreeDensityTerm
    push_cast
    rw [abs_of_pos (by positivity)]
    ring
  have e2 : completeThreeDensityTerm v (0, -1) = v ^ 2 := by
    unfold completeThreeDensityTerm
    push_cast
    rw [abs_of_neg (by nlinarith)]
    ring
  have e3 : completeThreeDensityTerm v (-2, 1) = 2 * v - v ^ 2 := by
    unfold completeThreeDensityTerm
    push_cast
    rw [abs_of_neg (by nlinarith)]
    ring
  rw [e1, e2, e3]
  push_cast
  ring

def completeThreeWalkEigenvalue : Fin 2 → ℤ := ![0, 3]

theorem completeThreeWalkTable_eigen : ∀ a : Fin 3, ∀ j : Fin 2, ∀ i : Fin 3,
    ∑ r, (if (⊤ : SimpleGraph (Fin 3)).Adj i r then
      completeWalkTable 3 a j i - completeWalkTable 3 a j r else 0) =
      completeThreeWalkEigenvalue j * completeWalkTable 3 a j i := by
  decide +kernel

theorem completeThreeWalkTable_sum : ∀ a b : Fin 3,
    ∑ j, completeWalkTable 3 a j b = if b = a then 3 else 0 := by
  decide +kernel

theorem completeThree_walk_row (k : ℕ) (t : ℝ) (y : Fin k → Fin 3) :
    transitionMatrix (generator (independentWalksRates k completeThreeRates)) t 0 y =
      (∏ ν, (1 + 2 * Real.exp (-3 * t)) ^ indicatorZero (y ν) *
        (1 - Real.exp (-3 * t)) ^ indicatorNonzero (y ν)) / ((3 : ℕ) : ℝ) ^ k := by
  rw [transitionMatrix_independentWalks_unitRates_apply ⊤ (completeWalkTable 3)
    completeThreeWalkEigenvalue (N := 3) (by norm_num) completeThreeWalkTable_eigen
    completeThreeWalkTable_sum t 0 y, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  push_cast
  congr 1
  refine Finset.prod_congr rfl fun ν _ => ?_
  rw [Fin.sum_univ_two]
  generalize y ν = b
  fin_cases b <;>
    simp [completeWalkTable, completeThreeWalkEigenvalue, indicatorZero, indicatorNonzero] <;>
    ring

theorem completeThree_walk_multiset :
    (Finset.univ : Finset (Fin 3 → Fin 3)).val.map
        (fun y => (∑ ν, indicatorZero (y ν), ∑ ν, indicatorNonzero (y ν))) =
      Multiset.replicate 8 (0, 3) + Multiset.replicate 12 (1, 2) + Multiset.replicate 6 (2, 1) +
        Multiset.replicate 1 (3, 0) := by
  decide +kernel

theorem completeThree_walk_distance {t : ℝ} (ht : 0 ≤ t) :
    worstCaseDistance (generator (independentWalksRates 3 completeThreeRates)) t =
      (30 * Real.exp (-3 * t) + 24 * Real.exp (-3 * t) ^ 2 - 8 * Real.exp (-3 * t) ^ 3 +
        6 * |3 * Real.exp (-3 * t) - 4 * Real.exp (-3 * t) ^ 3|) / 54 := by
  rw [worstCaseDistance_independentWalks_unitRates ⊤ (by decide),
    totalVariation_of_agreement (by norm_num) _ (1 + 2 * Real.exp (-3 * t))
      (1 - Real.exp (-3 * t)) indicatorZero indicatorNonzero (completeThree_walk_row 3 t)]
  have hsum : ∑ y : Fin 3 → Fin 3, |(1 + 2 * Real.exp (-3 * t)) ^ (∑ ν, indicatorZero (y ν)) *
        (1 - Real.exp (-3 * t)) ^ (∑ ν, indicatorNonzero (y ν)) - 1| =
      (((Finset.univ : Finset (Fin 3 → Fin 3)).val.map
        (fun y => (∑ ν, indicatorZero (y ν), ∑ ν, indicatorNonzero (y ν)))).map
          (powerTerm (1 + 2 * Real.exp (-3 * t)) (1 - Real.exp (-3 * t)))).sum := by
    rw [Multiset.map_map]
    rfl
  rw [hsum, completeThree_walk_multiset]
  simp only [Multiset.map_add, Multiset.map_replicate, Multiset.sum_add, Multiset.sum_replicate,
    nsmul_eq_mul]
  set v := Real.exp (-3 * t)
  have hv : 0 < v := Real.exp_pos _
  have hv1 : v ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have e03 : powerTerm (1 + 2 * v) (1 - v) (0, 3) = 3 * v - 3 * v ^ 2 + v ^ 3 := by
    show |(1 + 2 * v) ^ 0 * (1 - v) ^ 3 - 1| = _
    rw [show (1 + 2 * v) ^ 0 * (1 - v) ^ 3 - 1 = -(3 * v - 3 * v ^ 2 + v ^ 3) by ring, abs_neg,
      abs_of_nonneg (by nlinarith)]
  have e12 : powerTerm (1 + 2 * v) (1 - v) (1, 2) = 3 * v ^ 2 - 2 * v ^ 3 := by
    show |(1 + 2 * v) ^ 1 * (1 - v) ^ 2 - 1| = _
    rw [show (1 + 2 * v) ^ 1 * (1 - v) ^ 2 - 1 = -(3 * v ^ 2 - 2 * v ^ 3) by ring, abs_neg,
      abs_of_nonneg (by nlinarith)]
  have e21 : powerTerm (1 + 2 * v) (1 - v) (2, 1) = |3 * v - 4 * v ^ 3| := by
    show |(1 + 2 * v) ^ 2 * (1 - v) ^ 1 - 1| = _
    rw [show (1 + 2 * v) ^ 2 * (1 - v) ^ 1 - 1 = 3 * v - 4 * v ^ 3 by ring]
  have e30 : powerTerm (1 + 2 * v) (1 - v) (3, 0) = 6 * v + 12 * v ^ 2 + 8 * v ^ 3 := by
    show |(1 + 2 * v) ^ 3 * (1 - v) ^ 0 - 1| = _
    rw [show (1 + 2 * v) ^ 3 * (1 - v) ^ 0 - 1 = 6 * v + 12 * v ^ 2 + 8 * v ^ 3 by ring,
      abs_of_pos (by positivity)]
  rw [e03, e12, e21, e30]
  push_cast
  ring

theorem completeThree_lt {t : ℝ} (ht : 0 ≤ t) :
    worstCaseDistance (generator (interchangeRates 3 completeThreeRates)) t <
      worstCaseDistance (generator (independentWalksRates 3 completeThreeRates)) t := by
  rw [completeThree_interchange_distance ht, completeThree_walk_distance ht]
  set v := Real.exp (-3 * t)
  have hv : 0 < v := Real.exp_pos _
  rcases le_or_gt 0 (3 * v - 4 * v ^ 3) with h | h
  · rw [abs_of_nonneg h]
    have h34 : 4 * v ^ 2 ≤ 3 := by nlinarith
    have hq : 0 < 12 + 15 * v - 32 * v ^ 2 := by
      rcases le_or_gt v (4 / 5) with h8 | h8
      · nlinarith
      · nlinarith
    nlinarith [mul_pos hv hq]
  · rw [abs_of_neg h]
    have h34 : 3 < 4 * v ^ 2 := by nlinarith
    have h8 : 4 / 5 < v := by nlinarith
    have hq : 0 < -24 + 15 * v + 16 * v ^ 2 := by nlinarith
    nlinarith [mul_pos hv hq]

theorem completeThree_walk_le {t : ℝ} (ht : 0 ≤ t) :
    worstCaseDistance (generator (independentWalksRates 3 completeThreeRates)) t ≤
      2 * Real.exp (-3 * t) := by
  rw [completeThree_walk_distance ht]
  set v := Real.exp (-3 * t)
  have hv : 0 < v := Real.exp_pos _
  have hv1 : v ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hv2 : v ^ 2 ≤ v := by nlinarith
  have hv3 : v ^ 3 ≤ v := by nlinarith
  have hv3' : 0 < v ^ 3 := pow_pos hv 3
  have habs : |3 * v - 4 * v ^ 3| ≤ 7 * v := abs_le.2 ⟨by linarith, by linarith⟩
  linarith

end

end B0155
