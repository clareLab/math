module

public import B0184.Ratios.Scalar

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

variable {A B : Type} [Fintype A] [Fintype B] {P : Table A B}

namespace Ratios



theorem three_halves {x : ℝ} (hx : 0 ≤ x) : x ^ (3 / 2 : ℝ) = √x ^ 3 := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hx]
  norm_num

theorem cauchy {a b d : A → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hd : ∀ i, 0 ≤ d i) (he : ∀ i, d i ^ 2 = a i * b i) :
    (∑ i, d i ^ (3 / 2 : ℝ)) ^ 4 ≤ (∑ i, a i) ^ 3 * ∑ i, b i ^ 3 := by
  have h1 : (∑ i, d i ^ (3 / 2 : ℝ)) ^ 2 ≤
      (∑ i, a i) * (∑ i, b i * d i) := by
    have hh := sum_mul_sq_le_sq_mul_sq (s := univ) (fun i => √(a i))
      (fun i => √(b i * d i))
    have hu : ∀ i, √(a i) * √(b i * d i) = d i ^ (3 / 2 : ℝ) := by
      intro i
      rw [← Real.sqrt_mul (ha i), ← mul_assoc, ← he, ← pow_succ,
        Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul (hd i)]
      norm_num
    simpa only [hu, Real.sq_sqrt (ha _), Real.sq_sqrt (mul_nonneg (hb _) (hd _))] using hh
  have h2 : (∑ i, b i * d i) ^ 2 ≤ (∑ i, a i) * (∑ i, b i ^ 3) := by
    have hh := sum_mul_sq_le_sq_mul_sq (s := univ) (fun i => √(a i))
      (fun i => √(b i ^ 3))
    have hu : ∀ i, √(a i) * √(b i ^ 3) = b i * d i := by
      intro i
      rw [← Real.sqrt_mul (ha i), show a i * b i ^ 3 = (b i * d i) ^ 2 by
        rw [mul_pow, he]; ring, Real.sqrt_sq (mul_nonneg (hb i) (hd i))]
    simpa only [hu, Real.sq_sqrt (ha _), Real.sq_sqrt (pow_nonneg (hb _) 3)] using hh
  have h := pow_le_pow_left₀ (sq_nonneg _) h1 2
  rw [mul_pow, ← pow_mul] at h
  exact h.trans ((mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans_eq (by ring))

def mean (f : A → ℝ) := (∑ i, f i) / Fintype.card A

def deviation (f : A → ℝ) (i : A) := f i - mean f

def moment (f : A → ℝ) := ∑ i, |f i| ^ (3 / 2 : ℝ)

theorem mean_bounds [Nonempty A] {f : A → ℝ} (hf : ∀ i, 0 ≤ f i)
    (hs : ∑ i, f i ^ (3 / 2 : ℝ) = (Fintype.card A : ℝ)) :
    0 ≤ mean f ∧ mean f ≤ 1 := by
  have hn : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hh : ∀ i, 3 * f i ≤ 2 * f i ^ (3 / 2 : ℝ) + 1 := by
    intro i
    rw [three_halves (hf i)]
    nlinarith [Real.sq_sqrt (hf i), mul_nonneg (sq_nonneg (√(f i) - 1))
      (show 0 ≤ 2 * √(f i) + 1 by positivity)]
  have h := sum_le_sum (s := univ) fun i _ => hh i
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, hs, sum_const, card_univ, nsmul_eq_mul] at h
  exact ⟨div_nonneg (sum_nonneg fun i _ => hf i) hn.le, (div_le_one hn).mpr (by linarith)⟩

theorem moment_bound [Nonempty A] {f : A → ℝ} (hf : ∀ i, 0 ≤ f i)
    (hs : ∑ i, f i ^ (3 / 2 : ℝ) = (Fintype.card A : ℝ)) :
    moment (deviation f) ^ 4 ≤ (Fintype.card A : ℝ) ^ 4 * (2 * (1 - mean f ^ 2)) ^ 3 := by
  let n : ℝ := Fintype.card A
  have hn : 0 < n := by unfold n; exact_mod_cast Fintype.card_pos
  let r := fun i => √(f i)
  let t := √(mean f)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have hr : ∀ i, 0 ≤ r i := fun i => Real.sqrt_nonneg _
  have ht2 : t ^ 2 = mean f := Real.sq_sqrt (mean_bounds hf hs).1
  have ht1 : t ≤ 1 := by nlinarith [(mean_bounds hf hs).2]
  have hr2 : ∀ i, r i ^ 2 = f i := fun i => Real.sq_sqrt (hf i)
  let a := fun i => curvature (r i) t
  let b := fun i => quotient (r i) t
  have ha : ∀ i, 0 ≤ a i := fun i => by have := hr i; unfold a curvature; positivity
  have hb : ∀ i, 0 ≤ b i := fun i => by have := hr i; unfold b quotient; positivity
  have he : ∀ i, |deviation f i| ^ 2 = a i * b i := by
    intro i
    rw [sq_abs, deviation, ← ht2, ← hr2 i]
    exact scalar_identity (hr i) ht
  have h := cauchy ha hb (fun i => abs_nonneg _) he
  have hr3 : ∑ i, r i ^ 3 = n := by simpa only [three_halves (hf _)] using hs
  have hr' : ∑ i, f i = n * t ^ 2 := by rw [ht2, mean, mul_div_cancel₀ _ hn.ne']
  have ea : ∑ i, a i = n * (1 - t ^ 3) := by
    have e : ∀ i, a i = r i ^ 3 - 3 / 2 * t * f i + t ^ 3 / 2 := by
      intro i
      unfold a curvature
      rw [← hr2 i]; ring
    simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
      nsmul_eq_mul, hr3, hr']
    unfold n
    ring
  have eb : ∑ i, b i ^ 3 ≤ n * (512 / 81 * (1 + 2 * t ^ 3)) := by
    refine le_trans (sum_le_sum (s := univ) fun i _ => scalar_bound (hr i) ht) ?_
    rw [← mul_sum, sum_add_distrib, hr3, sum_const, card_univ, nsmul_eq_mul]
    unfold n
    exact le_of_eq (by ring)
  refine h.trans ((mul_le_mul_of_nonneg_left eb
    (pow_nonneg (sum_nonneg fun i _ => ha i) _)).trans ?_)
  rw [ea, ← ht2, ← pow_mul]
  have hu := mul_le_mul_of_nonneg_left (scalar_majorant ht ht1) (pow_nonneg hn.le 4)
  change _ ≤ n ^ 4 * _
  linarith only [hu]

end Ratios

end B0184
