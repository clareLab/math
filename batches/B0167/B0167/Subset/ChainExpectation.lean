module

public import B0167.Subset.ChainCapacity
public import B0167.Subset.SubsetAverage

@[expose] public section

namespace B0167

open Finset Matrix

noncomputable section

variable {n : ℕ} {J : ℕ} {T : ℕ → Matrix (Fin n) (Fin n) ℝ} {m : ℕ}

def capacityWeight (tail : ℕ → ℝ) (J i : ℕ) : ℝ :=
  ∑ h ∈ Ico (i + 1) (J + 1), (2 * tail (h - 1) + tail h)

theorem avg_levelExcess_le (hT : IsStochasticFrom T J) {h : ℕ} (hJ : h ≤ J) (tail : ℕ → ℝ)
    (htail : ∀ ω, avgSub n m (fun B => max (levelDensity J T m B (h - 1) ω - 2) 0) ≤
      tail (h - 1)) (ω : Fin (J + 1) → Fin n) :
    avgSub n m (fun B => levelExcess J T m B h ω / blockFactor J T h ω) ≤ tail (h - 1) := by
  have hU0 := blockFactor_nonneg hT hJ ω
  have ht0 : 0 ≤ tail (h - 1) :=
    le_trans (avgSub_nonneg fun B => le_max_right _ _) (htail ω)
  have e : (fun B => levelExcess J T m B h ω / blockFactor J T h ω) =
      fun B => (blockFactor J T h ω)⁻¹ * levelExcess J T m B h ω := by
    funext B
    rw [div_eq_inv_mul]
  rw [e, avgSub_mul_left]
  unfold levelExcess blockSum
  rw [avgSub_sum]
  have h1 : ∀ x, avgSub n m (fun B => if (chainBlocks n J).rel h x ω then
      max (levelDensity J T m B (h - 1) x - 2) 0 * chainLaw J T x else 0) ≤
      if (chainBlocks n J).rel h x ω then tail (h - 1) * chainLaw J T x else 0 := fun x => by
    split_ifs
    · have e2 : (fun B => max (levelDensity J T m B (h - 1) x - 2) 0 * chainLaw J T x) =
          fun B => chainLaw J T x * max (levelDensity J T m B (h - 1) x - 2) 0 := by
        funext B
        ring
      rw [e2, avgSub_mul_left, mul_comm]
      exact mul_le_mul_of_nonneg_right (htail x) (chainLaw_nonneg J T hT x)
    · unfold avgSub
      simp
  have h2 := Finset.sum_le_sum fun x (_ : x ∈ univ) => h1 x
  have h3 : ∑ x, (if (chainBlocks n J).rel h x ω then tail (h - 1) * chainLaw J T x else 0) =
      tail (h - 1) * blockFactor J T h ω := by
    rw [← blockSum_chainLaw_eq hT hJ ω]
    unfold blockSum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> ring
  rw [h3] at h2
  rcases hU0.eq_or_lt with h0 | hpos
  · rw [← h0, _root_.inv_zero, zero_mul]
    exact ht0
  · calc (blockFactor J T h ω)⁻¹ * ∑ x, avgSub n m (fun B => if (chainBlocks n J).rel h x ω then
          max (levelDensity J T m B (h - 1) x - 2) 0 * chainLaw J T x else 0)
        ≤ (blockFactor J T h ω)⁻¹ * (tail (h - 1) * blockFactor J T h ω) :=
          mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hU0)
      _ = tail (h - 1) := by field_simp

theorem capacity_diff_le (hT : IsStochasticFrom T J) {B : Finset (Fin n)} {i : ℕ} (hi : i < J)
    (ω : Fin (J + 1) → Fin n) :
    capacityMass (chainBlocks n J) (subsetSource J T m B) (doubleLaw J T) (i + 1) ω -
        capacityMass (chainBlocks n J) (subsetSource J T m B) (doubleLaw J T) (J + 1) ω ≤
      min (doubleLaw J T ω) (doubleLaw J T ω * ∑ h ∈ Ico (i + 1) (J + 1),
        (2 * (levelExcess J T m B h ω / blockFactor J T h ω) +
          (if 3 / 2 < levelDensity J T m B h ω then 1 else 0))) := by
  have hs₀ := source_nonneg hT m B
  have hc₀ := doubleLaw_nonneg hT (J := J)
  refine le_min ?_ ?_
  · have h1 := capacityMass_le_init (m := m) (B := B) hT (i + 1) ω
    have h2 := ((masses_nonneg (Bk := chainBlocks n J) hs₀ hc₀) (J + 1) ω).2
    linarith
  · rw [← sum_Ico_sub_succ (fun h => capacityMass (chainBlocks n J) (subsetSource J T m B)
      (doubleLaw J T) h ω) (by omega : i + 1 ≤ J + 1), Finset.mul_sum]
    refine Finset.sum_le_sum fun h hh => ?_
    have hh' := Finset.mem_Ico.1 hh
    exact capacity_step_le hT (by omega) (by omega) ω

theorem avg_transportCost_le (v : Fin n → Pt n) (hT : IsStochasticFrom T J) (hmn : m ≤ n)
    (tail : ℕ → ℝ)
    (htail : ∀ i ≤ J, ∀ ω, avgSub n m (fun B => (if 3 / 2 < levelDensity J T m B i ω then 1 else 0)
      + max (levelDensity J T m B i ω - 2) 0) ≤ tail i) :
    avgSub n m (fun B => transportCost v J T m B) ≤
      ∑ i ∈ range J, (∑ ω, stepCost v J i ω * chainLaw J T ω) *
        (tail i + 2 * min 1 (capacityWeight tail J i)) := by
  have hmax : ∀ i ≤ J, ∀ ω, avgSub n m (fun B => max (levelDensity J T m B i ω - 2) 0) ≤
      tail i := fun i hi ω => le_trans (avgSub_le fun B _ => by
        have : (0 : ℝ) ≤ if 3 / 2 < levelDensity J T m B i ω then 1 else 0 := by
          split_ifs <;> norm_num
        linarith) (htail i hi ω)
  have hind : ∀ i ≤ J, ∀ ω, avgSub n m (fun B =>
      if 3 / 2 < levelDensity J T m B i ω then (1 : ℝ) else 0) ≤ tail i :=
    fun i hi ω => le_trans (avgSub_le fun B _ => by
      linarith [le_max_right (levelDensity J T m B i ω - 2) 0]) (htail i hi ω)
  have hP0 := chainLaw_nonneg J T hT
  have hsc0 := stepCost_nonneg v J
  refine le_trans (avgSub_le fun B _ => transportCost_le v hT m B) ?_
  rw [avgSub_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have hiJ := Finset.mem_range.1 hi
  rw [avgSub_add, avgSub_sum, avgSub_sum]
  have hsrc : ∑ ω, avgSub n m (fun B => stepCost v J i ω *
      sourceMass (chainBlocks n J) (subsetSource J T m B) (doubleLaw J T) (i + 1) ω) ≤
      ∑ ω, stepCost v J i ω * chainLaw J T ω * tail i := by
    rw [← avgSub_sum]
    simp_rw [sum_stepCost_mul_sourceMass v hT hiJ]
    rw [avgSub_sum]
    refine Finset.sum_le_sum fun ω _ => ?_
    have e : (fun B => stepCost v J i ω * max (levelDensity J T m B i ω - 2) 0 * chainLaw J T ω) =
        fun B => (stepCost v J i ω * chainLaw J T ω) * max (levelDensity J T m B i ω - 2) 0 := by
      funext B
      ring
    rw [e, avgSub_mul_left]
    exact mul_le_mul_of_nonneg_left (hmax i hiJ.le ω) (mul_nonneg (hsc0 i ω) (hP0 ω))
  have hcap : ∑ ω, avgSub n m (fun B => stepCost v J i ω *
      (capacityMass (chainBlocks n J) (subsetSource J T m B) (doubleLaw J T) (i + 1) ω -
        capacityMass (chainBlocks n J) (subsetSource J T m B) (doubleLaw J T) (J + 1) ω)) ≤
      ∑ ω, stepCost v J i ω * chainLaw J T ω * (2 * min 1 (capacityWeight tail J i)) := by
    refine Finset.sum_le_sum fun ω _ => ?_
    rw [avgSub_mul_left]
    have hD0 : 0 ≤ doubleLaw J T ω := doubleLaw_nonneg hT ω
    have h1 : avgSub n m (fun B =>
        capacityMass (chainBlocks n J) (subsetSource J T m B) (doubleLaw J T) (i + 1) ω -
          capacityMass (chainBlocks n J) (subsetSource J T m B) (doubleLaw J T) (J + 1) ω) ≤
        min (doubleLaw J T ω) (doubleLaw J T ω * capacityWeight tail J i) := by
      refine le_trans (avgSub_le fun B _ => capacity_diff_le hT hiJ ω) ?_
      refine le_trans (avgSub_min_le hmn _ _) (min_le_min_left _ ?_)
      rw [avgSub_mul_left]
      refine mul_le_mul_of_nonneg_left ?_ hD0
      rw [avgSub_sum]
      unfold capacityWeight
      refine Finset.sum_le_sum fun h hh => ?_
      have hh' := Finset.mem_Ico.1 hh
      rw [avgSub_add, avgSub_mul_left]
      have h2 := avg_levelExcess_le (m := m) hT (h := h) (by omega) tail
        (fun ω' => hmax (h - 1) (by omega) ω') ω
      have h3 := hind h (by omega) ω
      linarith
    have e : min (doubleLaw J T ω) (doubleLaw J T ω * capacityWeight tail J i) =
        2 * chainLaw J T ω * min 1 (capacityWeight tail J i) := by
      rw [mul_min_of_nonneg _ _ (by have := hP0 ω; linarith : (0 : ℝ) ≤ 2 * chainLaw J T ω),
        mul_one]
      unfold doubleLaw
      rfl
    rw [e] at h1
    calc stepCost v J i ω * avgSub n m (fun B =>
          capacityMass (chainBlocks n J) (subsetSource J T m B) (doubleLaw J T) (i + 1) ω -
            capacityMass (chainBlocks n J) (subsetSource J T m B) (doubleLaw J T) (J + 1) ω)
        ≤ stepCost v J i ω * (2 * chainLaw J T ω * min 1 (capacityWeight tail J i)) :=
          mul_le_mul_of_nonneg_left h1 (hsc0 i ω)
      _ = stepCost v J i ω * chainLaw J T ω * (2 * min 1 (capacityWeight tail J i)) := by ring
  calc _ ≤ ∑ ω, stepCost v J i ω * chainLaw J T ω * tail i +
        ∑ ω, stepCost v J i ω * chainLaw J T ω * (2 * min 1 (capacityWeight tail J i)) :=
        add_le_add hsrc hcap
    _ = _ := by
        rw [← Finset.sum_add_distrib, Finset.sum_mul]
        exact Finset.sum_congr rfl fun ω _ => by ring

end

end B0167
