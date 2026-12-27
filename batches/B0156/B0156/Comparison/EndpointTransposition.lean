module

public import B0156.Comparison.TranspositionEnergy
public import B0156.Sampling.BlockSampling

@[expose] public section

namespace B0156

open Matrix Equiv Finset

variable {n : ℕ}

lemma two_mul_le_of_pos {ζ a b : ℝ} (hζ : 0 < ζ) : 2 * (a * b) ≤ ζ * a ^ 2 + b ^ 2 / ζ := by
  have h4 : b ^ 2 / ζ * ζ = b ^ 2 := div_mul_cancel₀ _ hζ.ne'
  by_contra h
  push Not at h
  nlinarith [mul_lt_mul_of_pos_right h hζ, sq_nonneg (ζ * a - b)]

lemma normSq_add_le_of_pos {ζ : ℝ} (hζ : 0 < ζ) (a b : ℂ) :
    Complex.normSq (a + b) ≤ (1 + ζ) * Complex.normSq a + (1 + 1 / ζ) * Complex.normSq b := by
  rw [Complex.normSq_add, Complex.normSq_eq_norm_sq a, Complex.normSq_eq_norm_sq b]
  have h1 : (a * (starRingEnd ℂ) b).re ≤ ‖a‖ * ‖b‖ := by
    refine (Complex.re_le_norm _).trans (le_of_eq ?_)
    rw [norm_mul, Complex.norm_conj]
  have h2 := two_mul_le_of_pos (a := ‖a‖) (b := ‖b‖) hζ
  have e2 : (1 + 1 / ζ) * ‖b‖ ^ 2 = ‖b‖ ^ 2 + ‖b‖ ^ 2 / ζ := by
    rw [add_mul, one_mul, one_div, inv_mul_eq_div]
  rw [e2]
  linarith

lemma exchangeEnergy_add_le (s : Fin n → ℝ) (ψ χ : Config n → ℂ) (x y : Fin n) {ζ : ℝ}
    (hζ : 0 < ζ) : exchangeEnergy s (ψ + χ) x y ≤
      (1 + ζ) * exchangeEnergy s ψ x y + (1 + 1 / ζ) * exchangeEnergy s χ x y := by
  unfold exchangeEnergy
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun U _ => ?_
  split_ifs
  · have e : (s x : ℂ) * (ψ + χ) (insert x U) - (s y : ℂ) * (ψ + χ) (insert y U) =
        ((s x : ℂ) * ψ (insert x U) - (s y : ℂ) * ψ (insert y U)) +
          ((s x : ℂ) * χ (insert x U) - (s y : ℂ) * χ (insert y U)) := by
      simp only [Pi.add_apply]
      ring
    rw [e]
    exact normSq_add_le_of_pos hζ _ _
  · simp

lemma finsetCongr_swap_swap (x x' : Fin n) (W : Config n) :
    (swap x x').finsetCongr ((swap x x').finsetCongr W) = W := by
  rw [← finsetCongr_mul, swap_mul_self, finsetCongr_one]

lemma finsetCongr_insert (σ : Perm (Fin n)) (a : Fin n) (W : Config n) :
    σ.finsetCongr (insert a W) = insert (σ a) (σ.finsetCongr W) := by
  simp only [Equiv.finsetCongr_apply, Finset.map_insert, Equiv.coe_toEmbedding]

lemma exchangeEnergy_comp_swap (s : Fin n → ℝ) (ψ : Config n → ℂ) {x x' y : Fin n}
    (hs : s x = s x') (hyx : y ≠ x) (hyx' : y ≠ x') :
    exchangeEnergy s (fun U => ψ ((swap x x').finsetCongr U)) x y = exchangeEnergy s ψ x' y := by
  unfold exchangeEnergy
  rw [← Equiv.sum_comp (swap x x').finsetCongr]
  refine sum_congr rfl fun V _ => ?_
  have hy : swap x x' y = y := swap_apply_of_ne_of_ne hyx hyx'
  have hmx : x ∈ (swap x x').finsetCongr V ↔ x' ∈ V := by
    rw [mem_finsetCongr, swap_inv, swap_apply_left]
  have hmy : y ∈ (swap x x').finsetCongr V ↔ y ∈ V := by
    rw [mem_finsetCongr, swap_inv, hy]
  simp only [finsetCongr_insert, finsetCongr_swap_swap, swap_apply_left, hy, hs, hmx, hmy]

lemma sum_normSq_comp_swap_sub (ψ : Config n → ℂ) (x x' : Fin n) :
    ∑ U, Complex.normSq (ψ ((swap x x').finsetCongr U) - ψ U) =
      2 * transpositionEnergy ψ x x' := by
  rw [transpositionEnergy_eq, euclideanNorm_sq]
  have h : ∀ U, Complex.normSq (ψ ((swap x x').finsetCongr U) - ψ U) =
      Complex.normSq (swapDifference ψ x x' U) := fun U => by
    have e : ψ ((swap x x').finsetCongr U) - ψ U = -(ψ U - ψ ((swap x x').finsetCongr U)) :=
      (neg_sub _ _).symm
    rw [e, Complex.normSq_neg]
    rfl
  simp only [h]
  ring

lemma exchangeEnergy_eq_mul_transpositionEnergy (s : Fin n → ℝ) (ψ : Config n → ℂ)
    {x x' : Fin n} (hs : s x = s x') :
    exchangeEnergy s ψ x x' = s x ^ 2 * transpositionEnergy ψ x x' := by
  rw [transpositionEnergy_eq_exchangeEnergy]
  unfold exchangeEnergy
  rw [mul_sum]
  refine sum_congr rfl fun U _ => ?_
  split_ifs
  · simp only [Complex.ofReal_one, one_mul]
    rw [← hs, ← mul_sub, Complex.normSq_mul, Complex.normSq_ofReal]
    ring
  · rw [mul_zero]

theorem exchangeEnergy_transposition_le (s : Fin n → ℝ) {K ζ : ℝ} (hs : ∀ i, 1 ≤ s i)
    (hK : ∀ i, s i ^ 2 ≤ K ^ 2) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (ψ : Config n → ℂ)
    {x x' y : Fin n} (hsx : s x = s x') (hyx : y ≠ x) (hyx' : y ≠ x') :
    exchangeEnergy s ψ x' y ≤ (1 + ζ) * exchangeEnergy s ψ x y +
      16 * K ^ 2 / ζ * exchangeEnergy s ψ x x' := by
  set χ : Config n → ℂ := fun U => ψ ((swap x x').finsetCongr U) - ψ U with hχ
  have e : (fun U => ψ ((swap x x').finsetCongr U)) = ψ + χ := by
    funext U
    simp [hχ]
  have h1 := exchangeEnergy_add_le s ψ χ x y hζ
  rw [← e, exchangeEnergy_comp_swap s ψ hsx hyx hyx'] at h1
  have h2 := exchangeEnergy_le_mul_sum s hK χ x y
  have h3 : ∑ U, Complex.normSq (χ U) = 2 * transpositionEnergy ψ x x' :=
    sum_normSq_comp_swap_sub ψ x x'
  have h4 := exchangeEnergy_eq_mul_transpositionEnergy s ψ hsx
  have hT0 := transpositionEnergy_nonneg ψ x x'
  have h5 : transpositionEnergy ψ x x' ≤ exchangeEnergy s ψ x x' := by
    rw [h4]
    have : 1 ≤ s x ^ 2 := one_le_pow₀ (hs x)
    nlinarith
  have h6 : 1 + 1 / ζ ≤ 2 / ζ := by
    have := one_le_one_div hζ hζ1
    have e : 2 / ζ = 1 / ζ + 1 / ζ := by ring
    linarith
  have hK0 : 0 ≤ K ^ 2 := sq_nonneg _
  have hE0 := exchangeEnergy_nonneg s χ x y
  have h7 : exchangeEnergy s χ x y ≤ 4 * K ^ 2 * (2 * exchangeEnergy s ψ x x') := by
    rw [h3] at h2
    nlinarith
  have h8 : (1 + 1 / ζ) * exchangeEnergy s χ x y ≤
      2 / ζ * (4 * K ^ 2 * (2 * exchangeEnergy s ψ x x')) :=
    mul_le_mul h6 h7 hE0 (by positivity)
  have e2 : 2 / ζ * (4 * K ^ 2 * (2 * exchangeEnergy s ψ x x')) =
      16 * K ^ 2 / ζ * exchangeEnergy s ψ x x' := by ring
  linarith

theorem exchangeEnergy_endpoints_le (s : Fin n → ℝ) {K ζ : ℝ} (hs : ∀ i, 1 ≤ s i)
    (hK : ∀ i, s i ^ 2 ≤ K ^ 2) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (ψ : Config n → ℂ)
    {x x' y y' : Fin n} (hsx : s x = s x') (hsy : s y = s y') (h1 : y ≠ x) (h2 : y ≠ x')
    (h4 : y' ≠ x') :
    exchangeEnergy s ψ x' y' ≤ (1 + ζ) ^ 2 * exchangeEnergy s ψ x y +
      32 * K ^ 2 / ζ * (exchangeEnergy s ψ x x' + exchangeEnergy s ψ y y') := by
  have a := exchangeEnergy_transposition_le s hs hK hζ hζ1 ψ hsx h1 h2
  have b := exchangeEnergy_transposition_le s hs hK hζ hζ1 ψ hsy h2.symm h4.symm
  rw [exchangeEnergy_comm s ψ y' x', exchangeEnergy_comm s ψ y x'] at b
  have hc : 0 ≤ 16 * K ^ 2 / ζ := by positivity
  have hdx := exchangeEnergy_nonneg s ψ x x'
  have hdy := exchangeEnergy_nonneg s ψ y y'
  have hz : 0 ≤ 1 + ζ := by linarith
  have hb := mul_le_mul_of_nonneg_left a hz
  have hp := mul_le_mul_of_nonneg_right (show 1 + ζ ≤ 2 by linarith) (mul_nonneg hc hdx)
  have e : 32 * K ^ 2 / ζ = 2 * (16 * K ^ 2 / ζ) := by ring
  rw [e]
  nlinarith [mul_nonneg hc hdy]

end B0156
