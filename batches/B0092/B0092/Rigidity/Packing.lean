module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

namespace B0092

open Finset MeasureTheory
open scoped Pointwise

variable {m : ℕ}

def sqDist (y z : Fin m → ℝ) : ℝ := ∑ i, (y i - z i) ^ 2

theorem sqDist_comm (y z : Fin m → ℝ) : sqDist y z = sqDist z y := by
  unfold sqDist
  exact sum_congr rfl fun i _ => by ring

theorem sqDist_self (y : Fin m → ℝ) : sqDist y y = 0 := by
  simp [sqDist]

theorem sqDist_le_two_mul (x y z : Fin m → ℝ) :
    sqDist x z ≤ 2 * sqDist x y + 2 * sqDist y z := by
  unfold sqDist
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun i _ => by nlinarith [sq_nonneg (x i - 2 * y i + z i)]

def unitBallSq (m : ℕ) : Set (Fin m → ℝ) := {z | ∑ i, z i ^ 2 < 1}

theorem isOpen_unitBallSq : IsOpen (unitBallSq m) :=
  isOpen_lt (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2) continuous_const

theorem volume_unitBallSq_pos : 0 < volume (unitBallSq m) :=
  isOpen_unitBallSq.measure_pos volume ⟨0, by simp [unitBallSq]⟩

theorem volume_unitBallSq_lt_top : volume (unitBallSq m) < ⊤ := by
  refine lt_of_le_of_lt (measure_mono fun z hz => ?_) (measure_closedBall_lt_top (x := 0) (r := 1))
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  have hz' : ∑ i, z i ^ 2 < 1 := hz
  have h := single_le_sum (f := fun i => z i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
  rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one]
  linarith

theorem mem_smul_unitBallSq {β : ℝ} (hβ : 0 < β) (z : Fin m → ℝ) :
    z ∈ β • unitBallSq m ↔ ∑ i, z i ^ 2 < β ^ 2 := by
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hβ.ne']
  show ∑ i, (β⁻¹ • z) i ^ 2 < 1 ↔ _
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_sum]
  rw [inv_pow, inv_mul_lt_iff₀ (by positivity), mul_one]

theorem scalar_convex_sq {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) (y w : ℝ) :
    ((y + w) / (a + β)) ^ 2 ≤ (y / a) ^ 2 + (w / β) ^ 2 := by
  set p := y / a with hp
  set q := w / β with hq
  have hy : y = a * p := by rw [hp]; field_simp
  have hw : w = β * q := by rw [hq]; field_simp
  have hab : 0 < a + β := by linarith
  set l := a / (a + β) with hl
  have hl1 : 1 - l = β / (a + β) := by rw [hl]; field_simp; ring
  have e : (y + w) / (a + β) = l * p + (1 - l) * q := by
    rw [hl1, hl, hy, hw]
    field_simp
  have hl0 : 0 ≤ l := by positivity
  have hl1' : 0 ≤ 1 - l := by rw [hl1]; positivity
  rw [e]
  nlinarith [mul_nonneg (mul_nonneg hl0 hl1') (sq_nonneg (p - q)), sq_nonneg p, sq_nonneg q]

theorem card_mul_pow_le_of_separated (a : Fin m → ℝ) (ha : ∀ i, 0 < a i) {β : ℝ} (hβ : 0 < β)
    (Y : Finset (Fin m → ℝ)) (hY : ∀ y ∈ Y, ∑ i, (y i / a i) ^ 2 ≤ 1)
    (hsep : ∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' → 4 * β ^ 2 ≤ sqDist y y') :
    (Y.card : ℝ) * β ^ m ≤ ∏ i, (Real.sqrt 2 * (a i + β)) := by
  classical
  set B := unitBallSq m
  set ball' : (Fin m → ℝ) → Set (Fin m → ℝ) := fun y => (fun z => -y + z) ⁻¹' (β • B)
  have hmem : ∀ y z, z ∈ ball' y ↔ sqDist z y < β ^ 2 := by
    intro y z
    show -y + z ∈ β • B ↔ _
    rw [mem_smul_unitBallSq hβ]
    unfold sqDist
    simp only [Pi.add_apply, Pi.neg_apply, neg_add_eq_sub]
  have hvol_ball : ∀ y, volume (ball' y) = ENNReal.ofReal (β ^ m) * volume B := by
    intro y
    rw [show ball' y = (fun z => -y + z) ⁻¹' (β • B) from rfl, measure_preimage_add,
      Measure.addHaar_smul, Module.finrank_fin_fun, abs_of_pos (by positivity)]
  set b : Fin m → ℝ := fun i => Real.sqrt 2 * (a i + β) with hbdef
  have hb : ∀ i, 0 < b i := fun i => by have := ha i; positivity
  set L := Matrix.toLin' (Matrix.diagonal b)
  have hsub : ∀ y ∈ Y, ball' y ⊆ L '' B := by
    intro y hy z hz
    rw [hmem] at hz
    refine ⟨fun i => z i / b i, ?_, ?_⟩
    · show ∑ i, (z i / b i) ^ 2 < 1
      have h1 : ∀ i, (z i / b i) ^ 2 ≤ ((y i / a i) ^ 2 + ((z i - y i) / β) ^ 2) / 2 := by
        intro i
        have hs := scalar_convex_sq (ha i) hβ (y i) (z i - y i)
        rw [add_sub_cancel] at hs
        have hai := ha i
        have e : (z i / b i) ^ 2 = (z i / (a i + β)) ^ 2 / 2 := by
          simp only [hbdef, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
          field_simp
        rw [e]
        linarith
      have h2 : ∑ i, ((z i - y i) / β) ^ 2 < 1 := by
        simp only [div_pow]
        rw [← sum_div, div_lt_one (by positivity)]
        exact hz
      have h3 := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin m))) => h1 i
      rw [← sum_div, sum_add_distrib] at h3
      linarith [hY y hy]
    · funext i
      simp only [L, Matrix.toLin'_apply, Matrix.mulVec_diagonal]
      field_simp [(hb i).ne']
  have hdisj : (Y : Set (Fin m → ℝ)).PairwiseDisjoint ball' := by
    intro y hy y' hy' hne
    rw [Function.onFun, Set.disjoint_left]
    intro z hz hz'
    rw [hmem] at hz hz'
    have h := sqDist_le_two_mul y z y'
    rw [sqDist_comm y z] at h
    have := hsep y hy y' hy' hne
    linarith
  have hmeas : ∀ y ∈ Y, MeasurableSet (ball' y) := fun y _ => by
    show MeasurableSet ((fun z => -y + z) ⁻¹' (β • B))
    exact ((isOpen_unitBallSq.smul₀ hβ.ne').preimage
      (continuous_const.add continuous_id : Continuous fun z : Fin m → ℝ => -y + z)).measurableSet
  have hU := measure_biUnion_finset (μ := volume) hdisj hmeas
  have hle : volume (⋃ y ∈ Y, ball' y) ≤ volume (L '' B) :=
    measure_mono (Set.iUnion₂_subset hsub)
  rw [hU, Measure.addHaar_image_linearMap, LinearMap.det_toLin', Matrix.det_diagonal] at hle
  simp only [hvol_ball, sum_const, nsmul_eq_mul] at hle
  rw [← mul_assoc] at hle
  have hle' := (ENNReal.mul_le_mul_iff_left volume_unitBallSq_pos.ne'
    volume_unitBallSq_lt_top.ne).mp hle
  have hprod : 0 < ∏ i, b i := prod_pos fun i _ => hb i
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (abs_nonneg _), abs_of_pos hprod] at hle'
  exact hle'

theorem exists_separated_cover {ι : Type*} (s : Finset ι) (p : ι → Fin m → ℝ) {β : ℝ}
    (hβ : 0 < β) :
    ∃ Y : Finset (Fin m → ℝ), Y ⊆ s.image p ∧
      (∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' → 4 * β ^ 2 ≤ sqDist y y') ∧
      ∀ x ∈ s, ∃ y ∈ Y, sqDist (p x) y < 4 * β ^ 2 := by
  classical
  set F := (s.image p).powerset.filter fun Y : Finset (Fin m → ℝ) =>
    ∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' → 4 * β ^ 2 ≤ sqDist y y'
  have hF : F.Nonempty := ⟨∅, by simp [F]⟩
  obtain ⟨Y, hYF, hmax⟩ := F.exists_max_image card hF
  rw [mem_filter, mem_powerset] at hYF
  refine ⟨Y, hYF.1, hYF.2, fun x hx => ?_⟩
  by_contra hno
  push Not at hno
  have hpY : p x ∉ Y := fun h => by
    have := hno (p x) h
    rw [sqDist_self] at this
    nlinarith
  have hins : insert (p x) Y ∈ F := by
    rw [mem_filter, mem_powerset]
    refine ⟨insert_subset (mem_image_of_mem p hx) hYF.1, fun y hy y' hy' hne => ?_⟩
    rw [mem_insert] at hy hy'
    rcases hy with rfl | hy <;> rcases hy' with rfl | hy'
    · exact absurd rfl hne
    · exact hno _ hy'
    · rw [sqDist_comm]
      exact hno _ hy
    · exact hYF.2 y hy y' hy' hne
  have := hmax _ hins
  rw [card_insert_of_notMem hpY] at this
  omega

end B0092
