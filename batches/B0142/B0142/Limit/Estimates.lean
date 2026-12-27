module

public import B0142.Limit.Sequence

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal

theorem abs_sq_mul_cutoff_le {K : ℝ} (hK : 0 ≤ K) (u : ℝ) :
    |u ^ 2 * max 0 (min 1 (K + 1 - |u|))| ≤ (K + 1) ^ 2 := by
  have h0 : 0 ≤ max 0 (min 1 (K + 1 - |u|)) := le_max_left _ _
  rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) h0)]
  rcases le_total (K + 1) |u| with h | h
  · have : max 0 (min 1 (K + 1 - |u|)) = 0 :=
      max_eq_left (le_trans (min_le_right _ _) (by linarith))
    rw [this, mul_zero]
    positivity
  · have h1 : max 0 (min 1 (K + 1 - |u|)) ≤ 1 := max_le (by norm_num) (min_le_left _ _)
    have h2 : u ^ 2 ≤ (K + 1) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h 2
    calc u ^ 2 * max 0 (min 1 (K + 1 - |u|)) ≤ u ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ ≤ (K + 1) ^ 2 := by linarith

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ] {n : ℕ}
  {M : α → Fin n → ℝ} {p : Fin n → ℝ} {ψ : ℝ → ℝ} {τ : ℝ}

theorem abs_integral_deviation_le (hpos : ∀ x i, 0 < M x i)
    (hMm : ∀ i, Measurable fun x ↦ M x i) (hint : ∀ i, Integrable (fun x ↦ M x i) μ)
    (hp : ∀ i, ∫ x, M x i ∂μ = p i) (hψ1 : ∀ s, 0 < s → s ≤ 2 → (s - 1) ^ 2 / 4 ≤ ψ s)
    (hψ2 : ∀ s, 2 ≤ s → s / 8 ≤ ψ s) (hψi : Integrable (fun x ↦ ψ (∑ i, M x i)) μ)
    (hτ : 0 < τ) (hJ : ∫ x, ψ (∑ i, M x i) ∂μ = τ ^ 4) (i : Fin n) :
    |∫ x, (min (M x i) 2 - p i) / τ ∂μ| ≤ 8 * τ ^ 3 := by
  have hS : ∀ x, 0 < ∑ j, M x j := fun x ↦
    Finset.sum_pos (fun j _ ↦ hpos x j) ⟨i, Finset.mem_univ _⟩
  have hmin : Integrable (fun x ↦ min (M x i) 2) μ :=
    Integrable.of_bound (by fun_prop) 2 (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hpos x i).le (by norm_num))]
      exact min_le_right _ _)
  have e : ∫ x, (min (M x i) 2 - p i) / τ ∂μ = -(∫ x, max (M x i - 2) 0 ∂μ) / τ := by
    rw [integral_div]
    congr 1
    have h1 : ∀ x, min (M x i) 2 - p i = M x i - p i - max (M x i - 2) 0 := fun x ↦ by
      rcases le_total (M x i) 2 with h | h
      · rw [min_eq_left h, max_eq_right (by linarith)]
        ring
      · rw [min_eq_right h, max_eq_left (by linarith)]
        ring
    simp_rw [h1]
    have hmax : Integrable (fun x ↦ max (M x i - 2) 0) μ :=
      ((hint i).sub (integrable_const 2)).pos_part
    have hA : Integrable (fun x ↦ M x i - p i) μ := (hint i).sub (integrable_const _)
    rw [integral_sub hA hmax, integral_sub (hint i) (integrable_const _), hp]
    simp
  rw [e, abs_div, abs_neg, abs_of_pos hτ, div_le_iff₀ hτ]
  have hmax : Integrable (fun x ↦ max (M x i - 2) 0) μ :=
    ((hint i).sub (integrable_const 2)).pos_part
  rw [abs_of_nonneg (integral_nonneg fun x ↦ le_max_right _ _)]
  have h2 : ∫ x, max (M x i - 2) 0 ∂μ ≤ ∫ x, 8 * ψ (∑ j, M x j) ∂μ := by
    refine integral_mono hmax (hψi.const_mul 8) fun x ↦ ?_
    refine le_trans ?_ (max_sub_two_le hψ1 hψ2 (hS x))
    have hle : M x i ≤ ∑ j, M x j :=
      Finset.single_le_sum (fun j _ ↦ (hpos x j).le) (Finset.mem_univ i)
    exact max_le_max (by linarith) le_rfl
  rw [integral_const_mul, hJ] at h2
  nlinarith

theorem abs_covariance_le {S Mi Mj pi pj : ℝ} (hS : 0 < S) (hi0 : 0 < Mi) (hiS : Mi ≤ S)
    (hj0 : 0 < Mj) (hjS : Mj ≤ S) (hpi0 : 0 ≤ pi) (hpi1 : pi ≤ 1) (hpj0 : 0 ≤ pj)
    (hpj1 : pj ≤ 1) : |(Mi - pi * S) * (Mj - pj * S) / S| ≤ S := by
  rw [abs_div, abs_of_pos hS, abs_mul, div_le_iff₀ hS]
  exact mul_le_mul (abs_sub_mul_le hS hi0.le hiS hpi0 hpi1)
    (abs_sub_mul_le hS hj0.le hjS hpj0 hpj1) (abs_nonneg _) hS.le

omit [IsProbabilityMeasure μ] in
theorem abs_integral_covariance_sub_le (hpos : ∀ x i, 0 < M x i)
    (hMm : ∀ i, Measurable fun x ↦ M x i) (hint : ∀ i, Integrable (fun x ↦ M x i) μ)
    (hp0 : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (hψ1 : ∀ s, 0 < s → s ≤ 2 → (s - 1) ^ 2 / 4 ≤ ψ s) (hψ2 : ∀ s, 2 ≤ s → s / 8 ≤ ψ s)
    (hψi : Integrable (fun x ↦ ψ (∑ i, M x i)) μ) (hτ : 0 < τ)
    (hJ : ∫ x, ψ (∑ i, M x i) ∂μ = τ ^ 4) (i j : Fin n)
    (hU2 : Integrable (fun x ↦ ((min (∑ l, M x l) 2 - 1) / τ ^ 2) ^ 2) μ)
    (hZ2 : ∀ l, Integrable (fun x ↦ ((min (M x l) 2 - p l) / τ) ^ 2) μ) :
    |(∫ x, (M x i - p i * ∑ l, M x l) * (M x j - p j * ∑ l, M x l) / (∑ l, M x l) ∂μ) / τ ^ 2 -
        ∫ x, (min (M x i) 2 - p i) / τ * ((min (M x j) 2 - p j) / τ) ∂μ| ≤
      τ * (2 * ∫ x, ((min (∑ l, M x l) 2 - 1) / τ ^ 2) ^ 2 ∂μ +
        ∫ x, ((min (M x i) 2 - p i) / τ) ^ 2 ∂μ + ∫ x, ((min (M x j) 2 - p j) / τ) ^ 2 ∂μ) +
        4 * τ ^ 2 * ∫ x, ((min (∑ l, M x l) 2 - 1) / τ ^ 2) ^ 2 ∂μ + 24 * τ ^ 2 := by
  have hS : ∀ x, 0 < ∑ l, M x l := fun x ↦
    Finset.sum_pos (fun l _ ↦ hpos x l) ⟨i, Finset.mem_univ _⟩
  have hMS : ∀ x l, M x l ≤ ∑ l, M x l := fun x l ↦
    Finset.single_le_sum (fun k _ ↦ (hpos x k).le) (Finset.mem_univ l)
  have hp1 : ∀ l, p l ≤ 1 := fun l ↦ by
    rw [← hsum]
    exact Finset.single_le_sum (fun k _ ↦ hp0 k) (Finset.mem_univ l)
  have hSi : Integrable (fun x ↦ ∑ l, M x l) μ := integrable_finsetSum _ fun l _ ↦ hint l
  have hSm : Measurable fun x ↦ ∑ l, M x l := Finset.measurable_sum _ fun l _ ↦ hMm l
  have hAi : Integrable (fun x ↦ (M x i - p i * ∑ l, M x l) * (M x j - p j * ∑ l, M x l) /
      (∑ l, M x l)) μ :=
    hSi.mono' ((((hMm i).sub (hSm.const_mul _)).mul ((hMm j).sub (hSm.const_mul _))).div
      hSm).aestronglyMeasurable (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs]
      exact abs_covariance_le (hS x) (hpos x i) (hMS x i) (hpos x j) (hMS x j) (hp0 i) (hp1 i)
        (hp0 j) (hp1 j))
  have hBi : Integrable (fun x ↦ (min (M x i) 2 - p i) / τ * ((min (M x j) 2 - p j) / τ)) μ :=
    ((hZ2 i).add (hZ2 j)).mono' (by fun_prop) (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      simp only [Pi.add_apply]
      nlinarith [sq_abs ((min (M x i) 2 - p i) / τ), sq_abs ((min (M x j) 2 - p j) / τ),
        sq_nonneg (|(min (M x i) 2 - p i) / τ| - |(min (M x j) 2 - p j) / τ|)])
  have hψ0 : ∀ x, 0 ≤ ψ (∑ l, M x l) := fun x ↦ nonneg_of_divergence_bounds hψ1 hψ2 (hS x)
  have hRi : Integrable (fun x ↦ τ * (2 * ((min (∑ l, M x l) 2 - 1) / τ ^ 2) ^ 2 +
      ((min (M x i) 2 - p i) / τ) ^ 2 + ((min (M x j) 2 - p j) / τ) ^ 2) +
      4 * τ ^ 2 * ((min (∑ l, M x l) 2 - 1) / τ ^ 2) ^ 2 + 24 * ψ (∑ l, M x l) / τ ^ 2) μ :=
    ((((hU2.const_mul 2).add (hZ2 i)).add (hZ2 j)).const_mul τ).add (hU2.const_mul _) |>.add
      ((hψi.const_mul 24).div_const _)
  rw [← integral_div, ← integral_sub (hAi.div_const _) hBi]
  refine (abs_integral_le_integral_abs).trans ((integral_mono
    ((hAi.div_const _).sub hBi).abs hRi fun x ↦ abs_covariance_sub_le (hS x) (hpos x i)
      (hMS x i) (hpos x j) (hMS x j) (hp0 i) (hp1 i) (hp0 j) (hp1 j) hτ (hψ0 x)
      (hψ2 _)).trans (le_of_eq ?_))
  have i6 : Integrable (fun x ↦ 2 * ((min (∑ l, M x l) 2 - 1) / τ ^ 2) ^ 2) μ := hU2.const_mul 2
  have i7 : Integrable (fun x ↦ 2 * ((min (∑ l, M x l) 2 - 1) / τ ^ 2) ^ 2 +
      ((min (M x i) 2 - p i) / τ) ^ 2) μ := i6.add (hZ2 i)
  have i1 : Integrable (fun x ↦ 2 * ((min (∑ l, M x l) 2 - 1) / τ ^ 2) ^ 2 +
      ((min (M x i) 2 - p i) / τ) ^ 2 + ((min (M x j) 2 - p j) / τ) ^ 2) μ := i7.add (hZ2 j)
  have i2 : Integrable (fun x ↦ τ * (2 * ((min (∑ l, M x l) 2 - 1) / τ ^ 2) ^ 2 +
      ((min (M x i) 2 - p i) / τ) ^ 2 + ((min (M x j) 2 - p j) / τ) ^ 2)) μ := i1.const_mul τ
  have i3 : Integrable (fun x ↦ 4 * τ ^ 2 * ((min (∑ l, M x l) 2 - 1) / τ ^ 2) ^ 2) μ :=
    hU2.const_mul _
  have i4 : Integrable (fun x ↦ τ * (2 * ((min (∑ l, M x l) 2 - 1) / τ ^ 2) ^ 2 +
      ((min (M x i) 2 - p i) / τ) ^ 2 + ((min (M x j) 2 - p j) / τ) ^ 2) +
      4 * τ ^ 2 * ((min (∑ l, M x l) 2 - 1) / τ ^ 2) ^ 2) μ := i2.add i3
  have i5 : Integrable (fun x ↦ 24 * ψ (∑ l, M x l) / τ ^ 2) μ := (hψi.const_mul 24).div_const _
  rw [integral_add i4 i5, integral_add i2 i3, integral_const_mul, integral_const_mul,
    integral_div, integral_const_mul, hJ, integral_add i7 (hZ2 j), integral_add i6 (hZ2 i),
    integral_const_mul]
  field_simp

theorem integral_cubic_le (hpos : ∀ x i, 0 < M x i) (hMm : ∀ i, Measurable fun x ↦ M x i)
    (hint : ∀ i, Integrable (fun x ↦ M x i) μ) (hp0 : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (hψ1 : ∀ s, 0 < s → s ≤ 2 → (s - 1) ^ 2 / 4 ≤ ψ s) (hψ2 : ∀ s, 2 ≤ s → s / 8 ≤ ψ s)
    (hψi : Integrable (fun x ↦ ψ (∑ i, M x i)) μ) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hJ : ∫ x, ψ (∑ i, M x i) ∂μ = τ ^ 4)
    (hU2 : Integrable (fun x ↦ ((min (∑ l, M x l) 2 - 1) / τ ^ 2) ^ 2) μ)
    (hU4 : ∫ x, ((min (∑ l, M x l) 2 - 1) / τ ^ 2) ^ 2 ∂μ ≤ 4)
    (hZ2 : ∀ l, Integrable (fun x ↦ ((min (M x l) 2 - p l) / τ) ^ 2) μ) {K : ℝ}
    (hK : ∀ l, ∫ x, ((min (M x l) 2 - p l) / τ) ^ 2 ∂μ ≤ K) {R T : ℝ} (hR : 0 ≤ R)
    (hT : ∀ l, ∫ x, max (((min (M x l) 2 - p l) / τ) ^ 2 - R) 0 ∂μ ≤ T) :
    (∫ x, ∑ i, (M x i - p i * ∑ j, M x j) ^ 2 / (∑ j, M x j) *
        min (∑ j, |M x j / (∑ k, M x k) - p j|) 1 ∂μ) / τ ^ 2 ≤
      n * (4 * T + 4 * R * τ * (n * (1 + K) + n * 5) + 24 * τ ^ 2) := by
  have hS : ∀ x, 0 < ∑ l, M x l := fun x ↦ by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      simp at hsum
    · exact Finset.sum_pos (fun l _ ↦ hpos x l) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hMS : ∀ x l, M x l ≤ ∑ l, M x l := fun x l ↦
    Finset.single_le_sum (fun k _ ↦ (hpos x k).le) (Finset.mem_univ l)
  have hp1 : ∀ l, p l ≤ 1 := fun l ↦ by
    rw [← hsum]
    exact Finset.single_le_sum (fun k _ ↦ hp0 k) (Finset.mem_univ l)
  have hSi : Integrable (fun x ↦ ∑ l, M x l) μ := integrable_finsetSum _ fun l _ ↦ hint l
  have hSm : Measurable fun x ↦ ∑ l, M x l := Finset.measurable_sum _ fun l _ ↦ hMm l
  have hψ0 : ∀ x, 0 ≤ ψ (∑ l, M x l) := fun x ↦ nonneg_of_divergence_bounds hψ1 hψ2 (hS x)
  set m : α → ℝ := fun x ↦ min (∑ j, |M x j / (∑ k, M x k) - p j|) 1 with hm
  have hmm : Measurable m := by
    refine Measurable.min (Finset.measurable_sum _ fun j _ ↦ ?_) measurable_const
    exact continuous_abs.measurable.comp (((hMm j).div hSm).sub measurable_const)
  have hm0 : ∀ x, 0 ≤ m x := fun x ↦ le_min (Finset.sum_nonneg fun j _ ↦ abs_nonneg _)
    zero_le_one
  have hm1 : ∀ x, m x ≤ 1 := fun x ↦ min_le_right _ _
  set f : Fin n → α → ℝ := fun i x ↦ (M x i - p i * ∑ j, M x j) ^ 2 / (∑ j, M x j) * m x
    with hf
  have hfi : ∀ i, Integrable (f i) μ := fun i ↦
    hSi.mono' ((((hMm i).sub (hSm.const_mul _)).pow_const 2).div hSm |>.mul hmm
      ).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        have h1 : (M x i - p i * ∑ j, M x j) ^ 2 / (∑ j, M x j) ≤ ∑ j, M x j := by
          rw [div_le_iff₀ (hS x), ← sq, ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _)
            (abs_sub_mul_le (hS x) (hpos x i).le (hMS x i) (hp0 i) (hp1 i)) 2
        have h0 : 0 ≤ (M x i - p i * ∑ j, M x j) ^ 2 / (∑ j, M x j) :=
          div_nonneg (sq_nonneg _) (hS x).le
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 (hm0 x))]
        exact (mul_le_of_le_one_right h0 (hm1 x)).trans h1)
  have hmax : ∀ l, Integrable (fun x ↦ max (((min (M x l) 2 - p l) / τ) ^ 2 - R) 0) μ := fun l ↦
    ((hZ2 l).sub (integrable_const R)).pos_part
  have hper : ∀ i, (∫ x, f i x ∂μ) / τ ^ 2 ≤ 4 * T + 4 * R * τ * (n * (1 + K) + n * 5) +
      24 * τ ^ 2 := by
    intro i
    have hc1 : Integrable (fun x ↦ (n : ℝ) * (1 + ((min (∑ l, M x l) 2 - 1) / τ ^ 2) ^ 2)) μ :=
      ((integrable_const 1).add hU2).const_mul _
    have hsumZ : Integrable (fun x ↦ ∑ j, (1 + ((min (M x j) 2 - p j) / τ) ^ 2)) μ :=
      integrable_finsetSum _ fun j _ ↦ (integrable_const 1).add (hZ2 j)
    have hb1 : Integrable (fun x ↦ ∑ j, (1 + ((min (M x j) 2 - p j) / τ) ^ 2) +
        n * (1 + ((min (∑ l, M x l) 2 - 1) / τ ^ 2) ^ 2)) μ :=
      hsumZ.add (((integrable_const 1).add hU2).const_mul _)
    have hb2 : Integrable (fun x ↦ 4 * max (((min (M x i) 2 - p i) / τ) ^ 2 - R) 0 +
        4 * R * τ * (∑ j, (1 + ((min (M x j) 2 - p j) / τ) ^ 2) +
          n * (1 + ((min (∑ l, M x l) 2 - 1) / τ ^ 2) ^ 2))) μ :=
      ((hmax i).const_mul 4).add (hb1.const_mul _)
    have hb3 : Integrable (fun x ↦ 4 * max (((min (M x i) 2 - p i) / τ) ^ 2 - R) 0 +
        4 * R * τ * (∑ j, (1 + ((min (M x j) 2 - p j) / τ) ^ 2) +
          n * (1 + ((min (∑ l, M x l) 2 - 1) / τ ^ 2) ^ 2)) +
        4 * τ ^ 2 * ((min (∑ l, M x l) 2 - 1) / τ ^ 2) ^ 2) μ := hb2.add (hU2.const_mul _)
    have hb4 : Integrable (fun x ↦ 8 * ψ (∑ l, M x l) / τ ^ 2) μ := (hψi.const_mul 8).div_const _
    rw [← integral_div]
    refine (integral_mono ((hfi i).div_const _) (hb3.add hb4) fun x ↦
      cubic_term_le (hpos x) hp0 hsum hτ hτ1 hR (hψ0 x) (hψ2 _) i).trans ?_
    rw [integral_add' hb3 hb4, integral_add hb2 (hU2.const_mul _), integral_add
      ((hmax i).const_mul 4) (hb1.const_mul _), integral_const_mul, integral_const_mul,
      integral_const_mul, integral_div, integral_const_mul, hJ, integral_add hsumZ hc1,
      integral_const_mul,
      integral_finsetSum _ fun j _ ↦ (show Integrable (fun x ↦ 1 + ((min (M x j) 2 - p j) / τ) ^ 2)
        μ from (integrable_const 1).add (hZ2 j))]
    have hs1 : ∑ j, ∫ x, (1 + ((min (M x j) 2 - p j) / τ) ^ 2) ∂μ ≤ n * (1 + K) := by
      calc ∑ j, ∫ x, (1 + ((min (M x j) 2 - p j) / τ) ^ 2) ∂μ ≤ ∑ _j : Fin n, (1 + K) :=
            Finset.sum_le_sum fun j _ ↦ by
              rw [integral_add (integrable_const 1) (hZ2 j)]
              simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
              linarith [hK j]
        _ = n * (1 + K) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hs2 : ∫ x, (1 + ((min (∑ l, M x l) 2 - 1) / τ ^ 2) ^ 2) ∂μ ≤ 5 := by
      rw [integral_add (integrable_const 1) hU2]
      simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
      linarith
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hRτ : 0 ≤ 4 * R * τ := by positivity
    have e1 : 8 * τ ^ 4 / τ ^ 2 = 8 * τ ^ 2 := by field_simp
    rw [e1]
    have k1 := hT i
    have k2 : 4 * R * τ * (∑ j, ∫ x, (1 + ((min (M x j) 2 - p j) / τ) ^ 2) ∂μ +
        n * ∫ x, (1 + ((min (∑ l, M x l) 2 - 1) / τ ^ 2) ^ 2) ∂μ) ≤
        4 * R * τ * (n * (1 + K) + n * 5) :=
      mul_le_mul_of_nonneg_left (add_le_add hs1 (mul_le_mul_of_nonneg_left hs2 hn0)) hRτ
    have k3 : 4 * τ ^ 2 * ∫ x, ((min (∑ l, M x l) 2 - 1) / τ ^ 2) ^ 2 ∂μ ≤ 16 * τ ^ 2 := by
      nlinarith [sq_nonneg τ]
    linarith
  have hsplit : (∫ x, ∑ i, (M x i - p i * ∑ j, M x j) ^ 2 / (∑ j, M x j) *
      min (∑ j, |M x j / (∑ k, M x k) - p j|) 1 ∂μ) / τ ^ 2 = ∑ i, (∫ x, f i x ∂μ) / τ ^ 2 := by
    rw [← Finset.sum_div, ← integral_finsetSum _ fun i _ ↦ hfi i]
  rw [hsplit]
  calc ∑ i, (∫ x, f i x ∂μ) / τ ^ 2 ≤ ∑ _i : Fin n,
        (4 * T + 4 * R * τ * (n * (1 + K) + n * 5) + 24 * τ ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ hper i
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end B0142
