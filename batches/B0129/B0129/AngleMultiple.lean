module

public import B0129.SignProduct
public import B0129.Statements.Main

@[expose] public section

namespace B0129

open MeasureTheory ProbabilityTheory Real Set
open B0070

theorem two_div_pi_mul_arcsin_cos {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ π) :
    2 / π * arcsin (cos θ) = 1 - 2 * θ / π := by
  rw [arcsin_eq_pi_div_two_sub_arccos, arccos_cos h0 hπ]
  field_simp

theorem deficit_prod_nonneg_three {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1) {b : ℝ}
    (hb : (γ[3]).real (halfSpace u b) = 1 / 2) :
    noiseStability (cos (15 * π / 32)) (halfSpace u b) -
        noiseStability (cos (15 * π / 32)) {x : EuclideanSpace ℝ (Fin 3) | 0 ≤ ∏ i, x i} =
      255 / 16384 ∧
    noiseStability (cos (4 * (15 * π / 32))) (halfSpace u b) -
        noiseStability (cos (4 * (15 * π / 32))) {x : EuclideanSpace ℝ (Fin 3) | 0 ≤ ∏ i, x i} =
      21 / 256 := by
  have hpi := pi_pos
  constructor
  · rw [noiseStability_deficit_prod_nonneg (by norm_num) hu hb ⟨neg_one_le_cos _, cos_le_one _⟩,
      two_div_pi_mul_arcsin_cos (by positivity) (by linarith)]
    have : 1 - 2 * (15 * π / 32) / π = 1 / 16 := by
      field_simp
      ring
    rw [this]
    norm_num
  · rw [noiseStability_deficit_prod_nonneg (by norm_num) hu hb ⟨neg_one_le_cos _, cos_le_one _⟩,
      show 4 * (15 * π / 32) = 2 * π - π / 8 by ring, cos_two_pi_sub,
      two_div_pi_mul_arcsin_cos (by positivity) (by linarith)]
    have : 1 - 2 * (π / 8) / π = 3 / 4 := by
      field_simp
      ring
    rw [this]
    norm_num

theorem one_sub_four_div_pow_le {N : ℝ} (hN : 8 ≤ N) (k : ℕ) (hk : (k : ℝ) = N ^ 2) :
    (1 - 4 / N) ^ k ≤ 1 / N := by
  have hN0 : 0 < N := by linarith
  have hx0 : 0 ≤ 1 - 4 / N := by
    rw [sub_nonneg, div_le_one hN0]
    linarith
  have h1 : 1 - 4 / N ≤ exp (-4 / N) := by
    have := add_one_le_exp (-4 / N)
    rw [neg_div] at this ⊢
    linarith
  have h2 : (1 - 4 / N) ^ k ≤ exp (-4 / N) ^ k := pow_le_pow_left₀ hx0 h1 k
  rw [← Real.exp_nat_mul, hk] at h2
  have h3 : N ^ 2 * (-4 / N) = -(4 * N) := by
    field_simp
  rw [h3, exp_neg] at h2
  have h4 : N ≤ exp (4 * N) := by
    have := add_one_le_exp (4 * N)
    linarith
  calc (1 - 4 / N) ^ k ≤ (exp (4 * N))⁻¹ := h2
    _ ≤ 1 / N := by
      rw [one_div]
      exact inv_anti₀ hN0 h4

theorem exists_deficit_cos_mul_gt (C : ℝ) {k : ℕ} (hk0 : 0 < k) (hk : 4 ∣ k) :
    ∃ (n : ℕ) (A : Set (EuclideanSpace ℝ (Fin n))) (g : ℝ),
      MeasurableSet A ∧ (γ[n]).real A = 1 / 2 ∧ 0 < g ∧ g < π / 2 ∧
      ∀ (u : EuclideanSpace ℝ (Fin n)) (b : ℝ), ‖u‖ = 1 →
        (γ[n]).real (halfSpace u b) = 1 / 2 →
        0 < noiseStability (cos g) (halfSpace u b) - noiseStability (cos g) A ∧
        C * (k * (noiseStability (cos g) (halfSpace u b) - noiseStability (cos g) A)) <
          noiseStability (cos (k * g)) (halfSpace u b) - noiseStability (cos (k * g)) A := by
  have hpi := pi_pos
  obtain ⟨j, rfl⟩ := hk
  have hj : (1 : ℝ) ≤ j := by
    have : 1 ≤ j := by omega
    exact_mod_cast this
  set N : ℕ := ⌈4 * j * |C|⌉₊ + 8 * j with hN
  have hNC : 4 * j * |C| + 8 * j ≤ (N : ℝ) := by
    rw [hN]
    push_cast
    linarith [Nat.le_ceil (4 * j * |C|)]
  have hjC : 0 ≤ j * |C| := by positivity
  have hN8 : (8 : ℝ) ≤ N := by linarith
  have hN0 : (0 : ℝ) < N := by linarith
  have hNn : 1 ≤ N := by exact_mod_cast (by linarith : (1 : ℝ) ≤ N)
  have hm : 1 ≤ N ^ 2 := Nat.one_le_pow _ _ hNn
  have hsmall : π / (2 * N) ≤ π / 16 :=
    div_le_div_of_nonneg_left hpi.le (by norm_num) (by linarith)
  have hsmall' : 2 * π * j / N ≤ π / 4 := by
    rw [div_le_div_iff₀ hN0 (by norm_num)]
    nlinarith
  have hpos : 0 < π / (2 * N) := by positivity
  refine ⟨N ^ 2, {x | 0 ≤ ∏ i, x i}, π / 2 - π / (2 * N), measurableSet_prod_nonneg,
    stdGaussian_real_prod_nonneg hm, by linarith, by linarith, fun u b hu hb ↦ ?_⟩
  rw [noiseStability_deficit_prod_nonneg hm hu hb ⟨neg_one_le_cos _, cos_le_one _⟩,
    noiseStability_deficit_prod_nonneg hm hu hb ⟨neg_one_le_cos _, cos_le_one _⟩,
    two_div_pi_mul_arcsin_cos (by linarith) (by linarith),
    show ((4 * j : ℕ) : ℝ) * (π / 2 - π / (2 * N)) = j * (2 * π) - 2 * π * j / N by
      push_cast; field_simp; ring, cos_nat_mul_two_pi_sub,
    two_div_pi_mul_arcsin_cos (by positivity) (by linarith)]
  have e1 : 1 - 2 * (π / 2 - π / (2 * N)) / π = 1 / N := by
    field_simp
    ring
  have e4 : 1 - 2 * (2 * π * j / N) / π = 1 - 4 * j / N := by
    field_simp
    ring
  rw [e1, e4]
  have ha0 : (0 : ℝ) < 1 / N := by positivity
  have ha1 : (1 : ℝ) / N < 1 := by
    rw [div_lt_one hN0]
    linarith
  have hpow : (1 / (N : ℝ)) ^ (N ^ 2) < 1 / N :=
    pow_lt_self_of_lt_one₀ ha0 ha1 (by nlinarith)
  have hpow0 : 0 ≤ (1 / (N : ℝ)) ^ (N ^ 2) := by positivity
  have hx0 : 0 ≤ 1 - 4 * j / (N : ℝ) := by
    rw [sub_nonneg, div_le_one hN0]
    linarith
  have hxle : 1 - 4 * j / (N : ℝ) ≤ 1 - 4 / N := by
    have : 4 / (N : ℝ) ≤ 4 * j / N := div_le_div_of_nonneg_right (by linarith) hN0.le
    linarith
  have hx := (pow_le_pow_left₀ hx0 hxle (N ^ 2)).trans
    (one_sub_four_div_pow_le hN8 (N ^ 2) (by push_cast; ring))
  refine ⟨by linarith, ?_⟩
  have hCy : C * (1 / N - (1 / (N : ℝ)) ^ (N ^ 2)) ≤ |C| * (1 / N) :=
    calc C * (1 / N - (1 / (N : ℝ)) ^ (N ^ 2)) ≤ |C| * (1 / N - (1 / (N : ℝ)) ^ (N ^ 2)) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith)
      _ ≤ |C| * (1 / N) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg C)
  have hCj := mul_le_mul_of_nonneg_left hCy (by linarith : (0 : ℝ) ≤ j)
  have key : j * (|C| * (1 / N)) < (1 - 4 * j / N - 1 / N) / 4 := by
    have e : (1 - 4 * j / (N : ℝ) - 1 / N) / 4 = (N - 4 * j - 1) / (4 * N) := by
      field_simp
    rw [e, mul_one_div, mul_div_assoc', div_lt_div_iff₀ hN0 (by positivity)]
    nlinarith
  push_cast
  linarith

theorem angle_multiple_deficit_comparison : Statements.AngleMultipleDeficitComparison := by
  refine ⟨fun n A u b g k hA hu hA2 hH2 h ↦ h.elim
      (fun h ↦ noiseStability_deficit_cos_mul_le hA hu hA2 hH2 h.1 h.2)
      fun h ↦ noiseStability_deficit_cos_mul_le_of_nonpos hA hu hA2 hH2 h.1 h.2,
    fun m hm ↦ ⟨measurableSet_prod_nonneg, stdGaussian_real_prod_nonneg hm,
      fun u b hu hb σ h1 h2 ↦ noiseStability_deficit_prod_nonneg hm hu hb ⟨h1, h2⟩⟩,
    fun u b hu hb ↦ deficit_prod_nonneg_three hu hb,
    fun C k hk0 hk ↦ exists_deficit_cos_mul_gt C hk0 hk⟩

end B0129
