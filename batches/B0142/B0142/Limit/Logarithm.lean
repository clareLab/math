module

public import B0142.Limit.Coordinates

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal

theorem abs_log_term_sub_le {z p m v τ R : ℝ} (hp : 0 < p) (hm : 0 < m) (hτ : 0 < τ)
    (hz : |z| ≤ R) (hτR : τ * R ≤ p / 2) (hτv : τ * |v| ≤ 1) :
    |p * (1 + τ * v) * log ((p + τ * z) / p) / τ ^ 2 - (z / τ + v * z - z ^ 2 / (2 * m))| ≤
      R ^ 2 * |1 / (2 * m) - 1 / (2 * p)| + τ * R ^ 2 * |v| / (2 * p) + 4 * τ * R ^ 3 / p ^ 2 := by
  set y := τ * z / p with hy
  have hR0 : 0 ≤ R := (abs_nonneg z).trans hz
  have hyabs : |y| ≤ 1 / 2 := by
    rw [hy, abs_div, abs_mul, abs_of_pos hτ, abs_of_pos hp, div_le_iff₀ hp]
    nlinarith [mul_le_mul_of_nonneg_left hz hτ.le]
  set r := log (1 + y) - y + y ^ 2 / 2 with hr
  have hrb : |r| ≤ 2 * |y| ^ 3 := abs_log_one_add_sub_le hyabs
  have harg : (p + τ * z) / p = 1 + y := by rw [hy]; field_simp
  have hlog : log ((p + τ * z) / p) = y - y ^ 2 / 2 + r := by rw [harg, hr]; ring
  have hv0 : 0 ≤ 1 + τ * v := by
    have := neg_abs_le v
    nlinarith
  have hv2 : 1 + τ * v ≤ 2 := by
    have := le_abs_self v
    nlinarith
  have e : p * (1 + τ * v) * log ((p + τ * z) / p) / τ ^ 2 - (z / τ + v * z - z ^ 2 / (2 * m)) =
      z ^ 2 * (1 / (2 * m) - 1 / (2 * p)) - τ * v * z ^ 2 / (2 * p) +
        p * (1 + τ * v) * r / τ ^ 2 := by
    rw [hlog, hy]
    field_simp
    ring
  rw [e]
  have hz2 : z ^ 2 ≤ R ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hz 2
  have t1 : |z ^ 2 * (1 / (2 * m) - 1 / (2 * p))| ≤ R ^ 2 * |1 / (2 * m) - 1 / (2 * p)| := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg z)]
    exact mul_le_mul_of_nonneg_right hz2 (abs_nonneg _)
  have t2 : |τ * v * z ^ 2 / (2 * p)| ≤ τ * R ^ 2 * |v| / (2 * p) := by
    rw [abs_div, abs_mul, abs_mul, abs_of_pos hτ, abs_of_nonneg (sq_nonneg z),
      abs_of_pos (by positivity : (0 : ℝ) < 2 * p)]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hz2 (mul_nonneg hτ.le (abs_nonneg v))]
  have t3 : |p * (1 + τ * v) * r / τ ^ 2| ≤ 4 * τ * R ^ 3 / p ^ 2 := by
    rw [abs_div, abs_mul, abs_mul, abs_of_pos hp, abs_of_nonneg hv0,
      abs_of_pos (by positivity : (0 : ℝ) < τ ^ 2)]
    have hy3 : |y| ^ 3 ≤ τ ^ 3 * R ^ 3 / p ^ 3 := by
      rw [hy, abs_div, abs_mul, abs_of_pos hτ, abs_of_pos hp, div_pow, mul_pow]
      gcongr
    have h1 : p * (1 + τ * v) * |r| ≤ p * 2 * (2 * (τ ^ 3 * R ^ 3 / p ^ 3)) := by
      have := hrb.trans (mul_le_mul_of_nonneg_left hy3 (by norm_num))
      have h2 : (1 + τ * v) * |r| ≤ 2 * (2 * (τ ^ 3 * R ^ 3 / p ^ 3)) :=
        mul_le_mul hv2 this (abs_nonneg _) (by norm_num)
      nlinarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have e2 : p * 2 * (2 * (τ ^ 3 * R ^ 3 / p ^ 3)) * p ^ 2 = 4 * τ * R ^ 3 * τ ^ 2 := by
      field_simp
      ring
    nlinarith [mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ p ^ 2)]
  calc _ ≤ |z ^ 2 * (1 / (2 * m) - 1 / (2 * p)) - τ * v * z ^ 2 / (2 * p)| +
        |p * (1 + τ * v) * r / τ ^ 2| := abs_add_le _ _
    _ ≤ |z ^ 2 * (1 / (2 * m) - 1 / (2 * p))| + |τ * v * z ^ 2 / (2 * p)| +
        |p * (1 + τ * v) * r / τ ^ 2| := by gcongr; exact abs_sub _ _
    _ ≤ _ := by linarith

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ] {n : ℕ}
  {M : α → Fin n → ℝ} {p : Fin n → ℝ} {ψ : ℝ → ℝ} {τ : ℝ}

theorem measureReal_close_log_le (hpos : ∀ x i, 0 < M x i)
    (hMm : ∀ i, Measurable fun x ↦ M x i) (hsum : ∑ i, p i = 1) (hp : ∀ i, 0 < p i)
    (hψ1 : ∀ s, 0 < s → s ≤ 2 → (s - 1) ^ 2 / 4 ≤ ψ s) (hψ2 : ∀ s, 2 ≤ s → s / 8 ≤ ψ s)
    (hψi : Integrable (fun x ↦ ψ (∑ i, M x i)) μ) (hτ : 0 < τ)
    (hJ : ∫ x, ψ (∑ i, M x i) ∂μ = τ ^ 4) {m v : Fin n → ℝ} (hm : ∀ i, 0 < m i) {R ε : ℝ}
    (hτR : ∀ i, τ * R ≤ p i / 2) (hτv : ∀ i, τ * |v i| ≤ 1)
    (hδ : ∑ i, (R ^ 2 * |1 / (2 * m i) - 1 / (2 * p i)| + τ * R ^ 2 * |v i| / (2 * p i) +
      4 * τ * R ^ 3 / p i ^ 2) < ε) :
    μ.real {x | ε ≤ |∑ i, p i * (1 + τ * v i) * log (M x i / p i) / τ ^ 2 -
        ((min (∑ i, M x i) 2 - 1) / τ ^ 2 - ∑ i, ((min (M x i) 2 - p i) / τ) ^ 2 / (2 * m i) +
          ∑ i, v i * ((min (M x i) 2 - p i) / τ))|} ≤
      4 * τ ^ 4 + ∑ i, μ.real {x | R < |(min (M x i) 2 - p i) / τ|} := by
  have hSm : Measurable fun x ↦ ∑ i, M x i := Finset.measurable_sum _ fun i _ ↦ hMm i
  have hS : ∀ x, 0 < ∑ i, M x i := fun x ↦ by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      simp at hsum
    · exact Finset.sum_pos (fun i _ ↦ hpos x i) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hsub : {x | ε ≤ |∑ i, p i * (1 + τ * v i) * log (M x i / p i) / τ ^ 2 -
        ((min (∑ i, M x i) 2 - 1) / τ ^ 2 - ∑ i, ((min (M x i) 2 - p i) / τ) ^ 2 / (2 * m i) +
          ∑ i, v i * ((min (M x i) 2 - p i) / τ))|} ⊆
      {x | 2 < ∑ i, M x i} ∪ ⋃ i ∈ Finset.univ, {x | R < |(min (M x i) 2 - p i) / τ|} := by
    intro x hx
    simp only [mem_ofPred_eq, mem_union, mem_iUnion, Finset.mem_univ, exists_true_left] at hx ⊢
    by_contra h
    push Not at h
    obtain ⟨h1, h2⟩ := h
    have hmin : ∀ i, min (M x i) 2 = M x i := fun i ↦ min_eq_left
      ((Finset.single_le_sum (fun j _ ↦ (hpos x j).le) (Finset.mem_univ i)).trans h1)
    set Z : Fin n → ℝ := fun i ↦ (min (M x i) 2 - p i) / τ with hZ
    have hMZ : ∀ i, M x i = p i + τ * Z i := fun i ↦ by
      simp only [hZ, hmin]
      field_simp
      ring
    have hsumZ := sum_deviation_eq hsum h1 (hpos x) hτ
    have hU : (min (∑ i, M x i) 2 - 1) / τ ^ 2 = ∑ i, Z i / τ := by
      rw [← Finset.sum_div]
      simp only [hZ] at hsumZ ⊢
      rw [hsumZ]
      field_simp
    have e : ∑ i, p i * (1 + τ * v i) * log (M x i / p i) / τ ^ 2 -
        ((min (∑ i, M x i) 2 - 1) / τ ^ 2 - ∑ i, Z i ^ 2 / (2 * m i) + ∑ i, v i * Z i) =
        ∑ i, (p i * (1 + τ * v i) * log ((p i + τ * Z i) / p i) / τ ^ 2 -
          (Z i / τ + v i * Z i - Z i ^ 2 / (2 * m i))) := by
      rw [hU]
      simp_rw [← hMZ]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      ring
    rw [e] at hx
    have hb := Finset.abs_sum_le_sum_abs (fun i ↦ p i * (1 + τ * v i) *
      log ((p i + τ * Z i) / p i) / τ ^ 2 - (Z i / τ + v i * Z i - Z i ^ 2 / (2 * m i)))
      Finset.univ
    have hb2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      abs_log_term_sub_le (hp i) (hm i) hτ (h2 i) (hτR i) (hτv i)
    linarith
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  have h1 := measureReal_gt_two_le (μ := μ) hS hSm hψ1 hψ2 hψi
  rw [hJ] at h1
  have h2 := measureReal_biUnion_finset_le (μ := μ) Finset.univ
    (fun i ↦ {x | R < |(min (M x i) 2 - p i) / τ|})
  linarith

end B0142
