module

public import B0103.Cyclotomic.Lift

@[expose] public section

namespace B0103

open Polynomial Finset

variable {p : ℕ}

noncomputable def lowTruncation (w : ℕ) (F : ℤ[X]) : ℤ[X] :=
  ∑ k ∈ range w, C (F.coeff k) * X ^ k

noncomputable def truncationQuotient (p w : ℕ) (F : ℤ[X]) : ℤ[X] :=
  ∑ k ∈ range w, C (F.coeff k / p) * X ^ k

theorem coeff_lowTruncation (w : ℕ) (F : ℤ[X]) (k : ℕ) :
    (lowTruncation w F).coeff k = if k < w then F.coeff k else 0 := by
  simp only [lowTruncation, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_range]

theorem X_pow_dvd_sub_lowTruncation (w : ℕ) (F : ℤ[X]) : X ^ w ∣ F - lowTruncation w F := by
  rw [X_pow_dvd_iff]
  intro d hd
  rw [coeff_sub, coeff_lowTruncation, ite_eq_left hd, sub_self]

theorem C_mul_truncationQuotient {w : ℕ} {F : ℤ[X]} (h : ∀ k < w, (p : ℤ) ∣ F.coeff k) :
    C (p : ℤ) * truncationQuotient p w F = lowTruncation w F := by
  rw [truncationQuotient, lowTruncation, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [← mul_assoc, ← C_mul, Int.mul_ediv_cancel' (h k (by simpa using hk))]

theorem eval_zero_truncationQuotient (hp : p ≠ 0) {w : ℕ} (hw : 0 < w) {F : ℤ[X]}
    (h0 : F.coeff 0 = p) : eval 0 (truncationQuotient p w F) = 1 := by
  rw [truncationQuotient, eval_finsetSum, Finset.sum_eq_single 0]
  · simp [h0, Int.ediv_self (by exact_mod_cast hp : (p : ℤ) ≠ 0)]
  · intro k _ hk
    simp [hk]
  · intro h
    simp at h
    omega

theorem natDegree_shiftedCyclotomic (hp : p.Prime) {j : ℕ} (hj : 0 < j) :
    (shiftedCyclotomic p j).natDegree = (p - 1) * p ^ (j - 1) := by
  have h1 : (X + 1 : ℤ[X]).natDegree = 1 := by
    rw [← C_1]
    exact natDegree_X_add_C 1
  rw [shiftedCyclotomic, natDegree_comp, natDegree_cyclotomic, Nat.totient_prime_pow hp hj, h1,
    mul_one, mul_comm]

theorem coeff_shiftedCyclotomic_dvd (hp : p.Prime) {j k : ℕ} (hj : 0 < j)
    (hk : k < (shiftedCyclotomic p j).natDegree) : (p : ℤ) ∣ (shiftedCyclotomic p j).coeff k := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  exact Ideal.mem_span_singleton.1 ((cyclotomic_prime_pow_comp_X_add_one_isEisensteinAt p n).mem hk)

theorem coeff_zero_shiftedCyclotomic (hp : p.Prime) {j : ℕ} (hj : 0 < j) :
    (shiftedCyclotomic p j).coeff 0 = p := by
  rw [coeff_zero_eq_eval_zero, eval_zero_shiftedCyclotomic hp hj]

def liftWeight (p ℓ : ℕ) : ℕ := (p - 1) * p ^ ℓ

noncomputable def lowerFactor (p ℓ : ℕ) : ℤ[X] :=
  truncationQuotient p (liftWeight p ℓ) (shiftedCyclotomic p (ℓ + 1))

noncomputable def upperFactor (p ℓ s : ℕ) : ℤ[X] :=
  truncationQuotient p (liftWeight p ℓ) (shiftedCyclotomic p (ℓ + s + 1))

theorem liftWeight_pos (hp : p.Prime) (ℓ : ℕ) : 0 < liftWeight p ℓ :=
  Nat.mul_pos (by have := hp.two_le; omega) (pow_pos hp.pos ℓ)

theorem low_coeff_dvd (hp : p.Prime) (ℓ s : ℕ) :
    ∀ k < liftWeight p ℓ, (p : ℤ) ∣ (shiftedCyclotomic p (ℓ + s + 1)).coeff k := by
  intro k hk
  apply coeff_shiftedCyclotomic_dvd hp (Nat.succ_pos _)
  rw [natDegree_shiftedCyclotomic hp (Nat.succ_pos _)]
  refine lt_of_lt_of_le hk ?_
  rw [liftWeight, Nat.succ_sub_one]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp.pos (by omega))

theorem C_mul_lowerFactor (hp : p.Prime) (ℓ : ℕ) :
    C (p : ℤ) * lowerFactor p ℓ = lowTruncation (liftWeight p ℓ) (shiftedCyclotomic p (ℓ + 1)) :=
  C_mul_truncationQuotient (by simpa using low_coeff_dvd hp ℓ 0)

theorem C_mul_upperFactor (hp : p.Prime) (ℓ s : ℕ) :
    C (p : ℤ) * upperFactor p ℓ s =
      lowTruncation (liftWeight p ℓ) (shiftedCyclotomic p (ℓ + s + 1)) :=
  C_mul_truncationQuotient (low_coeff_dvd hp ℓ s)

theorem eval_zero_lowerFactor (hp : p.Prime) (ℓ : ℕ) : eval 0 (lowerFactor p ℓ) = 1 :=
  eval_zero_truncationQuotient hp.ne_zero (liftWeight_pos hp ℓ)
    (coeff_zero_shiftedCyclotomic hp (Nat.succ_pos _))

theorem eval_zero_upperFactor (hp : p.Prime) (ℓ s : ℕ) : eval 0 (upperFactor p ℓ s) = 1 :=
  eval_zero_truncationQuotient hp.ne_zero (liftWeight_pos hp ℓ)
    (coeff_zero_shiftedCyclotomic hp (Nat.succ_pos _))

theorem X_pow_dvd_factor_difference (hp : p.Prime) (ℓ s : ℕ) :
    X ^ liftWeight p ℓ ∣ lowerFactor p ℓ * shiftedCyclotomic p (ℓ + s + 1) -
      upperFactor p ℓ s * shiftedCyclotomic p (ℓ + 1) := by
  obtain ⟨Gp, hGp⟩ := X_pow_dvd_sub_lowTruncation (liftWeight p ℓ) (shiftedCyclotomic p (ℓ + s + 1))
  obtain ⟨Gm, hGm⟩ := X_pow_dvd_sub_lowTruncation (liftWeight p ℓ) (shiftedCyclotomic p (ℓ + 1))
  have hTp := C_mul_upperFactor hp ℓ s
  have hTm := C_mul_lowerFactor hp ℓ
  refine ⟨lowerFactor p ℓ * Gp - upperFactor p ℓ s * Gm, ?_⟩
  linear_combination lowerFactor p ℓ * hGp - upperFactor p ℓ s * hGm -
    lowerFactor p ℓ * hTp + upperFactor p ℓ s * hTm

noncomputable def liftNumerator (p ℓ s : ℕ) (B : ℤ[X]) : ℤ[X] :=
  lowerFactor p ℓ * shiftedCyclotomic p (ℓ + s + 1) * B -
    upperFactor p ℓ s * shiftedCyclotomic p (ℓ + 1) * liftReduction p ℓ B

theorem X_pow_dvd_liftNumerator (hp : p.Prime) (ℓ s : ℕ) (B : ℤ[X]) :
    X ^ liftWeight p ℓ ∣ liftNumerator p ℓ s B := by
  have h1 : liftNumerator p ℓ s B =
      lowerFactor p ℓ * shiftedCyclotomic p (ℓ + s + 1) * (B - liftReduction p ℓ B) +
        (lowerFactor p ℓ * shiftedCyclotomic p (ℓ + s + 1) -
          upperFactor p ℓ s * shiftedCyclotomic p (ℓ + 1)) * liftReduction p ℓ B := by
    rw [liftNumerator]
    ring
  rw [h1]
  exact dvd_add (dvd_mul_of_dvd_right (X_pow_dvd_sub_liftReduction hp ℓ B) _)
    (dvd_mul_of_dvd_left (X_pow_dvd_factor_difference hp ℓ s) _)

noncomputable def liftMap (p ℓ s : ℕ) (B : ℤ[X]) : ℤ[X] :=
  liftNumerator p ℓ s B /ₘ X ^ liftWeight p ℓ

theorem X_pow_mul_liftMap (hp : p.Prime) (ℓ s : ℕ) (B : ℤ[X]) :
    X ^ liftWeight p ℓ * liftMap p ℓ s B = liftNumerator p ℓ s B := by
  have hmon : (X ^ liftWeight p ℓ : ℤ[X]).Monic := monic_X_pow _
  have h := modByMonic_add_div (liftNumerator p ℓ s B) (X ^ liftWeight p ℓ)
  rw [(modByMonic_eq_zero_iff_dvd hmon).2 (X_pow_dvd_liftNumerator hp ℓ s B), zero_add] at h
  exact h

theorem liftMap_eq_of_X_pow_mul (hp : p.Prime) (ℓ s : ℕ) {B V : ℤ[X]}
    (h : X ^ liftWeight p ℓ * V = liftNumerator p ℓ s B) : liftMap p ℓ s B = V := by
  apply mul_left_cancel₀ (pow_ne_zero (liftWeight p ℓ) (X_ne_zero : (X : ℤ[X]) ≠ 0))
  rw [X_pow_mul_liftMap hp, h]

theorem liftNumerator_add (ℓ s : ℕ) (B D : ℤ[X]) :
    liftNumerator p ℓ s (B + D) = liftNumerator p ℓ s B + liftNumerator p ℓ s D := by
  simp only [liftNumerator, map_add]
  ring

theorem liftMap_add (hp : p.Prime) (ℓ s : ℕ) (B D : ℤ[X]) :
    liftMap p ℓ s (B + D) = liftMap p ℓ s B + liftMap p ℓ s D := by
  apply liftMap_eq_of_X_pow_mul hp
  rw [mul_add, X_pow_mul_liftMap hp, X_pow_mul_liftMap hp, liftNumerator_add]

theorem liftMap_zero (hp : p.Prime) (ℓ s : ℕ) : liftMap p ℓ s 0 = 0 := by
  apply liftMap_eq_of_X_pow_mul hp
  simp [liftNumerator]

noncomputable def liftMapHom (hp : p.Prime) (ℓ s : ℕ) : ℤ[X] →+ ℤ[X] where
  toFun := liftMap p ℓ s
  map_zero' := liftMap_zero hp ℓ s
  map_add' := liftMap_add hp ℓ s

end B0103
