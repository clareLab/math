module

public import B0206.Interpolation.Couple.Basic

@[expose] public section

noncomputable section

namespace B0206.Interpolation

open Finset

theorem two_rpow_pos (x : ℝ) : 0 < (2 : ℝ) ^ x := Real.rpow_pos_of_pos two_pos x

theorem two_rpow_nonneg (x : ℝ) : 0 ≤ (2 : ℝ) ^ x := (two_rpow_pos x).le

theorem two_rpow_mul_rpow (x a p : ℝ) (ha : 0 ≤ a) :
    ((2 : ℝ) ^ x * a) ^ p = (2 : ℝ) ^ (x * p) * a ^ p := by
  rw [Real.mul_rpow (two_rpow_nonneg x) ha, ← Real.rpow_mul (by norm_num)]

section Series

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {A B : E → ℝ}

def kTerm (A B : E → ℝ) (p : ℝ) (j : ℤ) (f : E) : ℝ :=
  (2 : ℝ) ^ (-(j : ℝ) * (1 - 1 / p)) * kFun A B ((2 : ℝ) ^ (j : ℝ)) f

omit [Module ℝ E] in
theorem kNorm_eq (p : ℝ) (f : E) :
    kNorm A B p f = (∑' j : ℤ, kTerm A B p j f ^ p) ^ (1 / p) := rfl

theorem kTerm_nonneg (hA : IsNormFun A) (hB : IsNormFun B) (p : ℝ) (j : ℤ) (f : E) :
    0 ≤ kTerm A B p j f :=
  mul_nonneg (two_rpow_nonneg _) (kFun_nonneg hA hB (two_rpow_nonneg _) f)

theorem kTerm_le_left (hA : IsNormFun A) (hB : IsNormFun B) (p : ℝ) (j : ℤ) (f : E) :
    kTerm A B p j f ≤ (2 : ℝ) ^ (-(j : ℝ) * (1 - 1 / p)) * A f :=
  mul_le_mul_of_nonneg_left (kFun_le_left hA hB (two_rpow_nonneg _) f) (two_rpow_nonneg _)

theorem kTerm_le_right (hA : IsNormFun A) (hB : IsNormFun B) (p : ℝ) (j : ℤ) (f : E) :
    kTerm A B p j f ≤ (2 : ℝ) ^ ((j : ℝ) / p) * B f := by
  refine (mul_le_mul_of_nonneg_left (kFun_le_right hA hB (two_rpow_nonneg _) f)
    (two_rpow_nonneg _)).trans (le_of_eq ?_)
  rw [← mul_assoc, ← Real.rpow_add two_pos]
  congr 2
  ring

theorem kTerm_smul [FiniteDimensional ℝ E] (hA : IsNormFun A) (hB : IsNormFun B) (p : ℝ) (j : ℤ)
    (c : ℝ) (f : E) :
    kTerm A B p j (c • f) = |c| * kTerm A B p j f := by
  simp only [kTerm]
  rw [kFun_smul hA hB (two_rpow_nonneg _)]
  ring

theorem kTerm_add_le [FiniteDimensional ℝ E] (hA : IsNormFun A) (hB : IsNormFun B) (p : ℝ)
    (j : ℤ) (f g : E) :
    kTerm A B p j (f + g) ≤ kTerm A B p j f + kTerm A B p j g := by
  simp only [kTerm]
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (kFun_add_le hA hB (two_rpow_nonneg _) f g) (two_rpow_nonneg _)

theorem kTerm_summable (hA : IsNormFun A) (hB : IsNormFun B) {p : ℝ} (hp : 1 < p) (f : E) :
    Summable fun j : ℤ => kTerm A B p j f ^ p := by
  have hp0 : 0 < p := by linarith
  apply Summable.of_nat_of_neg
  · have hr0 : 0 ≤ (2 : ℝ) ^ (-(p - 1)) := two_rpow_nonneg _
    have hr1 : (2 : ℝ) ^ (-(p - 1)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
      (by linarith)
    refine Summable.of_nonneg_of_le (fun n => Real.rpow_nonneg (kTerm_nonneg hA hB p _ f) _)
      (fun n => ?_) ((summable_geometric_of_lt_one hr0 hr1).mul_left (A f ^ p))
    calc kTerm A B p (n : ℤ) f ^ p ≤ ((2 : ℝ) ^ (-((n : ℤ) : ℝ) * (1 - 1 / p)) * A f) ^ p :=
          Real.rpow_le_rpow (kTerm_nonneg hA hB p _ f) (kTerm_le_left hA hB p _ f) hp0.le
      _ = A f ^ p * ((2 : ℝ) ^ (-(p - 1))) ^ n := by
          rw [two_rpow_mul_rpow _ _ _ (hA.nonneg f), ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num), mul_comm]
          congr 2
          push_cast
          field_simp
  · refine Summable.of_nonneg_of_le (fun n => Real.rpow_nonneg (kTerm_nonneg hA hB p _ f) _)
      (fun n => ?_) ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
        (by norm_num)).mul_left (B f ^ p))
    calc kTerm A B p (-(n : ℤ)) f ^ p ≤ ((2 : ℝ) ^ (((-(n : ℤ) : ℤ) : ℝ) / p) * B f) ^ p :=
          Real.rpow_le_rpow (kTerm_nonneg hA hB p _ f) (kTerm_le_right hA hB p _ f) hp0.le
      _ = B f ^ p * (2⁻¹ : ℝ) ^ n := by
          rw [two_rpow_mul_rpow _ _ _ (hB.nonneg f), mul_comm, inv_pow, ← Real.rpow_natCast,
            ← Real.rpow_neg (by norm_num)]
          congr 2
          push_cast
          field_simp

theorem kTerm_le_kNorm (hA : IsNormFun A) (hB : IsNormFun B) {p : ℝ} (hp : 1 < p) (j : ℤ)
    (f : E) : kTerm A B p j f ≤ kNorm A B p f := by
  have hp0 : 0 < p := by linarith
  have h1 : kTerm A B p j f ^ p ≤ ∑' i : ℤ, kTerm A B p i f ^ p :=
    (kTerm_summable hA hB hp f).le_tsum j
      (fun i _ => Real.rpow_nonneg (kTerm_nonneg hA hB p i f) _)
  calc kTerm A B p j f = (kTerm A B p j f ^ p) ^ (1 / p) := by
        rw [← Real.rpow_mul (kTerm_nonneg hA hB p j f), mul_one_div_cancel hp0.ne',
          Real.rpow_one]
    _ ≤ kNorm A B p f := by
        rw [kNorm_eq]
        exact Real.rpow_le_rpow (Real.rpow_nonneg (kTerm_nonneg hA hB p j f) _) h1
          (by positivity)

omit [Module ℝ E] in
theorem kTerm_zero (p : ℝ) (f : E) : kTerm A B p 0 f = kFun A B 1 f := by
  simp [kTerm]

theorem isNormFun_kNorm [FiniteDimensional ℝ E] (hA : IsNormFun A) (hB : IsNormFun B) {p : ℝ}
    (hp : 1 < p) :
    IsNormFun (kNorm A B p) where
  nonneg f :=
    Real.rpow_nonneg (tsum_nonneg fun j => Real.rpow_nonneg (kTerm_nonneg hA hB p j f) _) _
  add_le f g := by
    have hp0 : 0 < p := by linarith
    obtain ⟨hs, hle⟩ := Real.Lp_add_le_tsum_of_nonneg hp.le (fun j => kTerm_nonneg hA hB p j f)
      (fun j => kTerm_nonneg hA hB p j g) (kTerm_summable hA hB hp f) (kTerm_summable hA hB hp g)
    refine le_trans ?_ hle
    rw [kNorm_eq]
    refine Real.rpow_le_rpow (tsum_nonneg fun j => Real.rpow_nonneg (kTerm_nonneg hA hB p j _) _)
      ?_ (by positivity)
    exact (kTerm_summable hA hB hp (f + g)).tsum_le_tsum
      (fun j => Real.rpow_le_rpow (kTerm_nonneg hA hB p j _) (kTerm_add_le hA hB p j f g) hp0.le)
      hs
  smul c f := by
    have hp0 : 0 < p := by linarith
    rw [kNorm_eq, kNorm_eq]
    simp_rw [kTerm_smul hA hB, Real.mul_rpow (abs_nonneg c) (kTerm_nonneg hA hB p _ f)]
    rw [tsum_mul_left, Real.mul_rpow (by positivity)
      (tsum_nonneg fun j => Real.rpow_nonneg (kTerm_nonneg hA hB p j f) _),
      ← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hp0.ne', Real.rpow_one]
  eq_zero f h := by
    have h1 := kTerm_le_kNorm hA hB hp 0 f
    rw [h, kTerm_zero] at h1
    exact kFun_eq_zero hA hB one_pos f (le_antisymm h1 (kFun_nonneg hA hB zero_le_one f))

end Series

end B0206.Interpolation
