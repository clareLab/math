module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Topology.MetricSpace.Thickening

public section

namespace B0198.Arithmetic

open Metric MeasureTheory Module Set

variable {ι : Type*} [Fintype ι]

theorem cube_net {δ : ℝ} (hd : 0 < δ) :
    ∃ g : (ι → Fin (⌊δ⁻¹⌋₊ + 1)) → ι → ℝ,
      (∀ j, g j ∈ Icc 0 1) ∧ ∀ x ∈ Icc (0 : ι → ℝ) 1, ∃ j, dist x (g j) ≤ δ := by
  let g (j : ι → Fin (⌊δ⁻¹⌋₊ + 1)) (i : ι) := ((j i).val : ℝ) * δ
  refine ⟨g, ?_, ?_⟩
  · intro j
    refine ⟨fun i => mul_nonneg (Nat.cast_nonneg _) hd.le, fun i => ?_⟩
    change ((j i).val : ℝ) * δ ≤ 1
    rw [← le_div_iff₀ hd, one_div, ← Nat.le_floor_iff (inv_pos.mpr hd).le]
    exact Nat.le_of_lt_succ (j i).isLt
  intro x hx
  have he (i) : x i / δ ≤ δ⁻¹ := by
    rw [← one_div]
    exact div_le_div_of_nonneg_right (hx.2 i) hd.le
  let j (i : ι) : Fin (⌊δ⁻¹⌋₊ + 1) :=
    ⟨⌊x i / δ⌋₊, Nat.lt_succ_of_le (Nat.floor_mono (he i))⟩
  refine ⟨j, (dist_pi_le_iff hd.le).mpr fun i => ?_⟩
  have hl := (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg (hx.1 i) hd.le))
  have hu := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one (x i / δ))
  rw [Real.dist_eq]
  change |x i - (⌊x i / δ⌋₊ : ℝ) * δ| ≤ δ
  rw [abs_of_nonneg (sub_nonneg.mpr hl)]
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem cube_image_cover {f : (ι → ℝ) → E} {C : NNReal} {δ : ℝ} (hd : 0 < δ)
    (hf : LipschitzOnWith C f (Icc 0 1)) :
    μ.real (cthickening δ (f '' Icc 0 1)) ≤
      ((⌊δ⁻¹⌋₊ : ℝ) + 1) ^ Fintype.card ι * (((2 + (C : ℝ)) * δ) ^ finrank ℝ E *
        μ.real (closedBall 0 1)) := by
  classical
  obtain ⟨g, hg, hx⟩ := cube_net (ι := ι) hd
  let B := fun j => closedBall (f (g j)) ((2 + (C : ℝ)) * δ)
  have he : cthickening δ (f '' Icc 0 1) ⊆ ⋃ j, B j := by
    intro z hz
    obtain ⟨_, ⟨x, h, rfl⟩, h'⟩ := Set.mem_iUnion₂.mp
      (cthickening_subset_iUnion_closedBall_of_lt _ (show 0 < 2 * δ by positivity)
        (by linarith) hz)
    obtain ⟨j, hj⟩ := hx x h
    refine Set.mem_iUnion.mpr ⟨j, ?_⟩
    unfold B
    rw [mem_closedBall, add_mul]
    exact (dist_triangle z (f x) (f (g j))).trans (add_le_add h'
      ((hf.dist_le_mul x h (g j) (hg j)).trans (mul_le_mul_of_nonneg_left hj C.coe_nonneg)))
  have ht : IsCompact (⋃ j, B j) := isCompact_iUnion fun _ => isCompact_closedBall _ _
  refine (measureReal_mono he ht.measure_lt_top.ne).trans ((measureReal_iUnion_fintype_le B)
    |>.trans_eq ?_)
  simp only [B, μ.addHaar_real_closedBall' _ (show 0 ≤ (2 + (C : ℝ)) * δ by positivity),
    Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_add, Nat.cast_one]

end B0198.Arithmetic
