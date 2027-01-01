module

public import B0198.Arithmetic.CubeCover

@[expose] public section

namespace B0198.Arithmetic

open Metric MeasureTheory Module Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

def LinearVolumeBound (s : Set E) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → μ.real (cthickening δ s) ≤ C * δ

theorem cube_image_bound {ι : Type*} [Fintype ι] (hn : finrank ℝ E = Fintype.card ι + 1)
    {f : (ι → ℝ) → E} (hf : ContDiff ℝ 1 f) : LinearVolumeBound μ (f '' Icc 0 1) := by
  obtain ⟨C, hc⟩ := hf.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_Icc 0 1)
    isCompact_Icc
  let n := Fintype.card ι
  let A := (2 + (C : ℝ)) ^ (n + 1) * μ.real (closedBall 0 1)
  have ha : 0 ≤ A := by unfold A; positivity
  refine ⟨2 ^ n * A + 1, by positivity, fun δ hd h₁ => (cube_image_cover μ hd hc).trans ?_⟩
  have he : ((⌊δ⁻¹⌋₊ : ℝ) + 1) * δ ≤ 2 := by
    rw [add_mul, one_mul]
    have hl := mul_le_mul_of_nonneg_right (Nat.floor_le (inv_pos.mpr hd).le) hd.le
    rw [inv_mul_cancel₀ hd.ne'] at hl
    linarith
  rw [hn, mul_pow, pow_succ δ]
  calc
    _ = (((⌊δ⁻¹⌋₊ : ℝ) + 1) * δ) ^ n * A * δ := by
      unfold A n
      rw [mul_pow]
      ring
    _ ≤ 2 ^ n * A * δ := by gcongr
    _ ≤ _ := by gcongr; exact le_add_of_nonneg_right zero_le_one

variable {μ}

omit [BorelSpace E] in
theorem LinearVolumeBound.cover {ι : Type*} [Fintype ι] {s : Set E}
    {t : ι → Set E} (hc : ∀ i, IsCompact (t i)) (ht : ∀ i, LinearVolumeBound μ (t i))
    (hs : s ⊆ ⋃ i, t i) : LinearVolumeBound μ s := by
  classical
  choose C hp he using ht
  refine ⟨(∑ i, C i) + 1,
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ => (hp i).le) one_pos, fun δ hd h₁ => ?_⟩
  have hu : cthickening δ s ⊆ ⋃ i, cthickening δ (t i) := by
    apply (cthickening_subset_of_subset δ hs).trans
    rw [(isCompact_iUnion hc).cthickening_eq_biUnion_closedBall hd.le]
    intro x hx
    obtain ⟨y, hy, hx⟩ := mem_iUnion₂.mp hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨i, closedBall_subset_cthickening hi δ hx⟩
  have hfin : IsCompact (⋃ i, cthickening δ (t i)) :=
    isCompact_iUnion fun i => (hc i).cthickening
  refine (measureReal_mono hu hfin.measure_lt_top.ne).trans
    ((measureReal_iUnion_fintype_le _).trans ?_)
  rw [add_mul, Finset.sum_mul]
  exact (Finset.sum_le_sum fun i _ => he i δ hd h₁).trans
    (le_add_of_nonneg_right (by positivity))

end B0198.Arithmetic
