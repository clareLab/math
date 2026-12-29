module

public import B0184.Continuity.Quantization
public import B0184.Finite.Chain
public import B0184.Alphabet.Extension

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

variable {Ω A B U : Type} [Fintype Ω] [Fintype A] {μ : Ω → ℝ}

theorem negMulLog_tangent {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    negMulLog x ≤ -x * log y + y - x := by
  rcases hx.eq_or_lt with h | h
  · rw [← h, negMulLog_zero]
    linarith
  have hh := Real.log_le_sub_one_of_pos (div_pos hy h)
  rw [Real.log_div hy.ne' h.ne', div_sub_one h.ne'] at hh
  unfold negMulLog
  linarith [(le_div_iff₀ h).mp hh]

theorem entropyModulus_tangent {d : ℕ} (hd : 1 < d) {x u : ℝ} (hx : 0 ≤ x)
    (hu : 0 < u) (ht : u ≤ threshold d) :
    entropyModulus d x ≤ -log (1 - u) + x * slope d u := by
  let v := min x (threshold d)
  have hv : 0 ≤ v := le_min hx (threshold_mem hd).1.le
  have h1 : 0 < 1 - u := sub_pos.mpr (ht.trans_lt (threshold_mem hd).2)
  have h2 : 0 ≤ 1 - v := sub_nonneg.mpr ((min_le_right x _).trans (threshold_mem hd).2.le)
  rw [entropyModulus, ite_eq_right hd.not_ge]
  change binEntropy v + v * _ ≤ _
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  have hh := mul_le_mul_of_nonneg_right (show v ≤ x from min_le_left _ _)
    (slope_nonneg hd hu ht)
  unfold slope at hh ⊢
  linarith [negMulLog_tangent hv hu, negMulLog_tangent h2 h1]

theorem entropyModulus_average (hμ : IsLaw μ) (d : ℕ) {x : Ω → ℝ} {t : ℝ}
    (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, μ i * x i ≤ t) :
    ∑ i, μ i * entropyModulus d (x i) ≤ entropyModulus d t := by
  have hn : ∀ i ∈ (univ : Finset Ω), 0 ≤ μ i * x i :=
    fun i _ => mul_nonneg (hμ.1 _) (hx _)
  have ht := (sum_nonneg hn).trans hs
  rcases ht.eq_or_lt with h | h
  · rw [← h, entropyModulus_zero]
    apply sum_nonpos
    intro i hi
    have := (sum_eq_zero_iff_of_nonneg hn).mp (hs.trans_eq h.symm |>.antisymm (sum_nonneg hn))
      i hi
    rcases mul_eq_zero.mp this with h0 | h0 <;> simp [h0, entropyModulus_zero]
  rcases le_or_gt d 1 with hd | hd
  · simp [entropyModulus, hd]
  let u := min t (threshold d)
  have hu : 0 < u := lt_min h (threshold_mem hd).1
  have hb : u ≤ threshold d := min_le_right _ _
  have hh := sum_le_sum (s := univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (entropyModulus_tangent hd (hx i) hu hb) (hμ.1 i))
  refine hh.trans ?_
  simp only [mul_add, ← mul_assoc, sum_add_distrib, ← sum_mul, hμ.2, one_mul]
  rw [entropyModulus_affine hd]
  exact add_le_add_right (mul_le_mul_of_nonneg_right hs (slope_nonneg hd hu hb)) _

theorem weighted_square (hμ : IsLaw μ) (x : Ω → ℝ) :
    (∑ i, μ i * x i) ^ 2 ≤ ∑ i, μ i * x i ^ 2 := by
  let a := ∑ i, μ i * x i
  have h := sum_nonneg (s := univ) fun i _ => mul_nonneg (hμ.1 i) (sq_nonneg (x i - a))
  have he : ∀ i, μ i * (x i - a) ^ 2 =
      μ i * x i ^ 2 - 2 * a * (μ i * x i) + μ i * a ^ 2 := fun _ => by ring
  simp only [he, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, hμ.2] at h
  unfold a at h
  linarith

end B0184
