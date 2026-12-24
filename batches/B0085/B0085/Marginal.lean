module

public import B0031.SingleCopy
public import B0085.Product
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace B0085

open Matrix Statements B0031.Statements Complex

def realPartCoeff (x : Word) : ℤ :=
  if x = (0, 0, 1, 1) ∨ x = (1, 1, 0, 0) then 2
  else if x = (0, 1, 0, 1) ∨ x = (1, 0, 1, 0) ∨ x = (0, 1, 1, 0) ∨ x = (1, 0, 0, 1) then -1
  else 0

def imagPartCoeff (x : Word) : ℤ :=
  if x = (0, 1, 0, 1) ∨ x = (1, 0, 1, 0) then 1
  else if x = (0, 1, 1, 0) ∨ x = (1, 0, 0, 1) then -1
  else 0

def singletCoeff (p : Pair) : ℤ := if p = (0, 1) then 1 else if p = (1, 0) then -1 else 0

theorem avec_eq (x : Word) : B0031.avec x = (realPartCoeff x : ℝ) / (2 * Real.sqrt 6) := by
  unfold B0031.avec realPartCoeff
  split_ifs
  · rw [Int.cast_ofNat, div_mul_eq_div_div, div_self two_ne_zero]
  · norm_num
  · simp

theorem bvec_eq (x : Word) : B0031.bvec x = (imagPartCoeff x : ℝ) / (2 * Real.sqrt 2) := by
  unfold B0031.bvec imagPartCoeff
  split_ifs
  · norm_num
  · norm_num
  · simp

noncomputable def crossCoeff : ℂ := ((1 / (2 * Real.sqrt 6) * (1 / (2 * Real.sqrt 2)) : ℝ) : ℂ)

theorem state_mul_star (x y : Word) : state x * star (state y) =
    ((realPartCoeff x * realPartCoeff y + 3 * (imagPartCoeff x * imagPartCoeff y) : ℤ) : ℂ) / 24 +
      I * (((imagPartCoeff x * realPartCoeff y - realPartCoeff x * imagPartCoeff y : ℤ) : ℂ) *
        crossCoeff) := by
  have hp : ((1 / (2 * Real.sqrt 6) : ℝ) : ℂ) * ((1 / (2 * Real.sqrt 6) : ℝ) : ℂ) = 1 / 24 := by
    rw [← Complex.ofReal_mul, div_mul_div_comm, one_mul, mul_mul_mul_comm,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
    push_cast
    norm_num
  have hq : ((1 / (2 * Real.sqrt 2) : ℝ) : ℂ) * ((1 / (2 * Real.sqrt 2) : ℝ) : ℂ) = 1 / 8 := by
    rw [← Complex.ofReal_mul, div_mul_div_comm, one_mul, mul_mul_mul_comm,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    push_cast
    norm_num
  have ha : ∀ z : Word, ((B0031.avec z : ℝ) : ℂ) =
      (realPartCoeff z : ℂ) * ((1 / (2 * Real.sqrt 6) : ℝ) : ℂ) := fun z => by
    rw [avec_eq, div_eq_mul_one_div]
    push_cast
    ring
  have hb : ∀ z : Word, ((B0031.bvec z : ℝ) : ℂ) =
      (imagPartCoeff z : ℂ) * ((1 / (2 * Real.sqrt 2) : ℝ) : ℂ) := fun z => by
    rw [bvec_eq, div_eq_mul_one_div]
    push_cast
    ring
  rw [B0031.state_eq, B0031.state_eq, ha, ha, hb, hb, crossCoeff, Complex.ofReal_mul]
  simp only [star_add, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I,
    map_intCast]
  generalize ((1 / (2 * Real.sqrt 6) : ℝ) : ℂ) = U at hp ⊢
  generalize ((1 / (2 * Real.sqrt 2) : ℝ) : ℂ) = V at hq ⊢
  push_cast
  linear_combination ((realPartCoeff x : ℂ) * realPartCoeff y) * hp +
    ((imagPartCoeff x : ℂ) * imagPartCoeff y) * hq -
    ((imagPartCoeff x : ℂ) * imagPartCoeff y * V * V) * Complex.I_sq

noncomputable def singleMarginal (e : Pair → Pair → Word) : Matrix Pair Pair ℂ :=
  fun a a' => ∑ q : Pair, state (e a q) * star (state (e a' q))

noncomputable def singletProjection : Matrix Pair Pair ℂ :=
  fun a a' => ((singletCoeff a * singletCoeff a' : ℤ) : ℂ) / 2

theorem singleMarginal_eq (e : Pair → Pair → Word)
    (h1 : ∀ a a' : Pair, ∑ q : Pair, (realPartCoeff (e a q) * realPartCoeff (e a' q) +
      3 * (imagPartCoeff (e a q) * imagPartCoeff (e a' q))) =
        4 * (if a = a' then 1 else 0) + 4 * (singletCoeff a * singletCoeff a'))
    (h2 : ∀ a a' : Pair, ∑ q : Pair, (imagPartCoeff (e a q) * realPartCoeff (e a' q) -
      realPartCoeff (e a q) * imagPartCoeff (e a' q)) = 0) :
    singleMarginal e = ((1 / 2 : ℝ) : ℂ) • singletProjection +
      ((1 / 6 : ℝ) : ℂ) • (1 - singletProjection) := by
  ext a a'
  have e1 : singleMarginal e a a' =
      ((∑ q : Pair, (realPartCoeff (e a q) * realPartCoeff (e a' q) +
        3 * (imagPartCoeff (e a q) * imagPartCoeff (e a' q))) : ℤ) : ℂ) / 24 +
      I * ((((∑ q : Pair, (imagPartCoeff (e a q) * realPartCoeff (e a' q) -
        realPartCoeff (e a q) * imagPartCoeff (e a' q))) : ℤ) : ℂ) * crossCoeff) := by
    simp only [singleMarginal, state_mul_star]
    rw [Int.cast_sum, Int.cast_sum, Finset.sum_div, Finset.sum_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
  rw [e1, h1, h2]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
    singletProjection, smul_eq_mul]
  push_cast
  split_ifs <;> ring

theorem singleMarginal_cutAB : singleMarginal cutAB = ((1 / 2 : ℝ) : ℂ) • singletProjection +
    ((1 / 6 : ℝ) : ℂ) • (1 - singletProjection) :=
  singleMarginal_eq cutAB (by decide) (by decide)

theorem singleMarginal_cutAC : singleMarginal cutAC = ((1 / 2 : ℝ) : ℂ) • singletProjection +
    ((1 / 6 : ℝ) : ℂ) • (1 - singletProjection) :=
  singleMarginal_eq cutAC (by decide) (by decide)

theorem singletProjection_mul_self : singletProjection * singletProjection = singletProjection := by
  ext a b
  have h : ∑ j : Pair, singletCoeff a * singletCoeff j * (singletCoeff j * singletCoeff b) =
      2 * (singletCoeff a * singletCoeff b) := by
    revert a b
    decide
  have e1 : ∑ j : Pair, ((singletCoeff a * singletCoeff j : ℤ) : ℂ) / 2 *
      (((singletCoeff j * singletCoeff b : ℤ) : ℂ) / 2) =
      ((∑ j : Pair, singletCoeff a * singletCoeff j * (singletCoeff j * singletCoeff b) : ℤ) : ℂ)
        / 4 := by
    rw [Int.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  simp only [Matrix.mul_apply, singletProjection]
  rw [e1, h]
  push_cast
  ring

theorem conjTranspose_singletProjection : singletProjectionᴴ = singletProjection := by
  ext a b
  simp only [Matrix.conjTranspose_apply, singletProjection, star_div₀, Complex.star_def,
    map_intCast, map_ofNat]
  rw [mul_comm (singletCoeff b)]

theorem trace_singletProjection : singletProjection.trace = 1 := by
  have h : ∑ a : Pair, singletCoeff a * singletCoeff a = 2 := by decide
  simp only [trace, diag, singletProjection]
  rw [← Finset.sum_div, ← Int.cast_sum, h]
  norm_num

noncomputable def singletLevel (j : Fin 2) : Matrix Pair Pair ℂ :=
  if j = 0 then singletProjection else 1 - singletProjection

noncomputable def levelWeight (j : Fin 2) : ℝ := if j = 0 then 1 / 2 else 1 / 6

theorem singletLevel_mul (j k : Fin 2) :
    singletLevel j * singletLevel k = if j = k then singletLevel j else 0 := by
  have hP := singletProjection_mul_self
  fin_cases j <;> fin_cases k <;>
    simp [singletLevel, Matrix.mul_sub, Matrix.sub_mul, hP]

theorem conjTranspose_singletLevel (j : Fin 2) : (singletLevel j)ᴴ = singletLevel j := by
  fin_cases j <;> simp [singletLevel, conjTranspose_singletProjection]

theorem sum_singletLevel : ∑ j, singletLevel j = 1 := by
  simp [Fin.sum_univ_two, singletLevel]

theorem levelWeight_mul_trace (j : Fin 2) :
    (levelWeight j : ℂ) * (singletLevel j).trace = 1 / 2 := by
  have hc : (Fintype.card Pair : ℂ) = 4 := by simp
  fin_cases j
  · norm_num [levelWeight, singletLevel, trace_singletProjection]
  · norm_num [levelWeight, singletLevel, trace_sub, hc, trace_singletProjection]

theorem singleMarginal_cutAB_eq_sum :
    singleMarginal cutAB = ∑ j, (levelWeight j : ℂ) • singletLevel j := by
  rw [singleMarginal_cutAB, Fin.sum_univ_two]
  simp [levelWeight, singletLevel]

def pairSplit (n : ℕ) : (Fin n → Pair) ≃ Bits n × Bits n :=
  Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Fin 2) (fun _ => Fin 2)

def pairEquiv (n : ℕ) : Bits n × Bits n ≃ (Fin n → Pair) :=
  (pairSplit n).symm

theorem marginal_rhoPow (n : ℕ) :
    marginalAB (rhoPow n) =
      (piKronecker fun _ : Fin n => singleMarginal cutAB).submatrix (pairEquiv n) (pairEquiv n) ∧
    marginalAC (rhoPow n) =
      (piKronecker fun _ : Fin n => singleMarginal cutAC).submatrix (pairEquiv n)
        (pairEquiv n) := by
  refine ⟨?_, ?_⟩ <;>
  · ext x y
    simp only [marginalAB, marginalAC, rhoPow, Matrix.submatrix_apply, piKronecker_apply,
      singleMarginal]
    rw [Fintype.prod_sum, ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (pairSplit n).symm _ _ fun p => ?_
    simp only [statePow, star_prod, ← Finset.prod_mul_distrib]
    rfl

theorem marginalAC_rhoPow_eq (n : ℕ) : marginalAC (rhoPow n) = marginalAB (rhoPow n) := by
  rw [(marginal_rhoPow n).2, (marginal_rhoPow n).1, singleMarginal_cutAC, singleMarginal_cutAB]

end B0085
