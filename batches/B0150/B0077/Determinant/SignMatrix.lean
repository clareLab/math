module

public import B0077.Determinant.QuadraticForm
public import B0077.Spectral.GramDeterminant
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section

namespace B0077

open Finset Matrix

variable {r : ℕ}

def signMatrix {j : ℕ} (X : Fin j → Fin r → Fin 2) : Matrix (Fin j) (Fin r) ℝ :=
  fun i k => rademacherValue (X i k)

noncomputable def gramDeterminant {j : ℕ} (X : Fin j → Fin r → Fin 2) : ℝ :=
  (signMatrix X * (signMatrix X)ᵀ).det

noncomputable def rowWeight (x : Fin r → Fin 2) : ℝ := ∏ a, rademacherWeight (x a)

theorem gramDeterminant_nonneg {j : ℕ} (X : Fin j → Fin r → Fin 2) :
    0 ≤ gramDeterminant X := by
  have h := posSemidef_self_mul_conjTranspose (signMatrix X)
  rw [conjTranspose_eq_transpose_of_trivial] at h
  exact h.det_nonneg

theorem signMatrix_snoc_castSucc {j : ℕ} (X : Fin j → Fin r → Fin 2) (x : Fin r → Fin 2) :
    (signMatrix (Fin.snoc X x : Fin (j + 1) → Fin r → Fin 2)).submatrix Fin.castSucc id =
      signMatrix X := by
  ext i k
  simp [signMatrix]

theorem signMatrix_snoc_last {j : ℕ} (X : Fin j → Fin r → Fin 2) (x : Fin r → Fin 2) :
    signMatrix (Fin.snoc X x : Fin (j + 1) → Fin r → Fin 2) (Fin.last j) =
      fun k => rademacherValue (x k) := by
  ext k
  simp [signMatrix]

theorem gramDeterminant_snoc {j : ℕ} (X : Fin j → Fin r → Fin 2) (x : Fin r → Fin 2) :
    gramDeterminant (Fin.snoc X x : Fin (j + 1) → Fin r → Fin 2) =
      gramDeterminant X * ((fun k => rademacherValue (x k)) ⬝ᵥ
        (orthogonalComplementProjection (signMatrix X) *ᵥ fun k => rademacherValue (x k))) := by
  by_cases h : gramDeterminant X = 0
  · have h' : (signMatrix (Fin.snoc X x : Fin (j + 1) → Fin r → Fin 2) *
        (signMatrix (Fin.snoc X x : Fin (j + 1) → Fin r → Fin 2))ᵀ).det = 0 := by
      refine det_mul_transpose_eq_zero _ ?_
      rw [signMatrix_snoc_castSucc]
      exact h
    rw [gramDeterminant, h', h, zero_mul]
  · have h' := det_mul_transpose_succ (signMatrix (Fin.snoc X x : Fin (j + 1) → Fin r → Fin 2))
      (by rw [signMatrix_snoc_castSucc]; exact h)
    rw [signMatrix_snoc_castSucc, signMatrix_snoc_last] at h'
    rw [gramDeterminant, h']
    rfl

theorem sum_rowWeight_mul_gramDeterminant_snoc_pow_le {j : ℕ}
    (X : Fin j → Fin r → Fin 2) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ 4) :
    ∑ x, rowWeight x * gramDeterminant (Fin.snoc X x : Fin (j + 1) → Fin r → Fin 2) ^ k ≤
      gramDeterminant X ^ k * ∏ t ∈ range k, ((r : ℝ) - j + 2 * t) := by
  by_cases h : gramDeterminant X = 0
  · simp only [gramDeterminant_snoc, h, zero_mul, zero_pow (by omega : k ≠ 0), mul_zero,
      Finset.sum_const_zero, le_refl]
  · have hdet : (signMatrix X * (signMatrix X)ᵀ).det ≠ 0 := h
    set P := orthogonalComplementProjection (signMatrix X)
    have hP := transpose_orthogonalComplementProjection (signMatrix X)
    have hPP := orthogonalComplementProjection_mul_self hdet
    have htr := trace_orthogonalComplementProjection hdet
    rw [Fintype.card_fin] at htr
    have hE := expectation_quadraticForm_pow_le hP hPP hk
    rw [htr] at hE
    simp only [gramDeterminant_snoc, mul_pow]
    have e : ∑ x, rowWeight x * (gramDeterminant X ^ k *
        ((fun i => rademacherValue (x i)) ⬝ᵥ (P *ᵥ fun i => rademacherValue (x i))) ^ k) =
        gramDeterminant X ^ k * expectation rademacherWeight (fun x =>
          ((fun i => rademacherValue (x i)) ⬝ᵥ (P *ᵥ fun i => rademacherValue (x i))) ^ k) := by
      rw [expectation, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by rw [rowWeight]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hE (pow_nonneg (gramDeterminant_nonneg X) k)

theorem sum_rowWeight_mul_gramDeterminant_snoc {j : ℕ}
    (X : Fin j → Fin r → Fin 2) :
    ∑ x, rowWeight x * gramDeterminant (Fin.snoc X x : Fin (j + 1) → Fin r → Fin 2) =
      gramDeterminant X * ((r : ℝ) - j) := by
  by_cases h : gramDeterminant X = 0
  · simp only [gramDeterminant_snoc, h, zero_mul, mul_zero, Finset.sum_const_zero]
  · have hdet : (signMatrix X * (signMatrix X)ᵀ).det ≠ 0 := h
    have hP := transpose_orthogonalComplementProjection (signMatrix X)
    have htr := trace_orthogonalComplementProjection hdet
    rw [Fintype.card_fin] at htr
    have hE := expectation_quadraticForm hP
    rw [htr] at hE
    simp only [gramDeterminant_snoc]
    rw [← hE, expectation, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [rowWeight]; ring

theorem expectation_gramDeterminant_pow_le {j : ℕ} (hj : j ≤ r) {k : ℕ} (hk1 : 1 ≤ k)
    (hk : k ≤ 4) :
    expectation rowWeight (fun X : Fin j → Fin r → Fin 2 => gramDeterminant X ^ k) ≤
      ∏ i ∈ range j, ∏ t ∈ range k, ((r : ℝ) - i + 2 * t) := by
  induction j with
  | zero =>
    rw [expectation_zero _ _ Fin.elim0, gramDeterminant]
    simp
  | succ j ih =>
    rw [expectation_snoc, Finset.prod_range_succ]
    calc expectation rowWeight (fun X : Fin j → Fin r → Fin 2 => ∑ x, rowWeight x *
          gramDeterminant (Fin.snoc X x : Fin (j + 1) → Fin r → Fin 2) ^ k)
        ≤ expectation rowWeight (fun X : Fin j → Fin r → Fin 2 =>
          (∏ t ∈ range k, ((r : ℝ) - j + 2 * t)) * gramDeterminant X ^ k) := by
          refine expectation_mono (fun x => ?_) fun X => ?_
          · exact Finset.prod_nonneg fun a _ => by norm_num [rademacherWeight]
          · rw [mul_comm]
            exact sum_rowWeight_mul_gramDeterminant_snoc_pow_le X hk1 hk
      _ ≤ _ := by
          rw [expectation_const_mul, mul_comm]
          have hc : 0 ≤ ∏ t ∈ range k, ((r : ℝ) - j + 2 * t) := by
            refine Finset.prod_nonneg fun t _ => ?_
            have : (j : ℝ) + 1 ≤ r := by exact_mod_cast hj
            have : (0 : ℝ) ≤ 2 * t := by positivity
            linarith
          exact mul_le_mul_of_nonneg_right (ih (by omega)) hc

theorem expectation_gramDeterminant {j : ℕ} (hj : j ≤ r) :
    expectation rowWeight (fun X : Fin j → Fin r → Fin 2 => gramDeterminant X) =
      ∏ i ∈ range j, ((r : ℝ) - i) := by
  induction j with
  | zero =>
    rw [expectation_zero _ _ Fin.elim0, gramDeterminant]
    simp
  | succ j ih =>
    rw [expectation_snoc, Finset.prod_range_succ]
    simp only [sum_rowWeight_mul_gramDeterminant_snoc]
    rw [show (fun X : Fin j → Fin r → Fin 2 => gramDeterminant X * ((r : ℝ) - j)) =
      fun X => ((r : ℝ) - j) * gramDeterminant X from funext fun X => mul_comm _ _,
      expectation_const_mul, ih (by omega), mul_comm]

theorem prod_range_sub_eq (f : ℝ → ℝ) (r : ℕ) :
    ∏ i ∈ range r, f ((r : ℝ) - i) = ∏ i ∈ range r, f ((i : ℝ) + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.prod_range_succ', Finset.prod_range_succ]
    congr 1
    · rw [← ih]
      refine Finset.prod_congr rfl fun i _ => ?_
      congr 1
      push_cast
      ring
    · congr 1
      push_cast
      ring

theorem prod_range_add_mul_factorial (r m : ℕ) :
    (∏ i ∈ range r, (i + 1 + m)) * m.factorial = (r + m).factorial := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.prod_range_succ, mul_right_comm, ih, show r + 1 + m = (r + m) + 1 by ring,
      Nat.factorial_succ]
    ring

theorem factorial_add_le (r m : ℕ) :
    (r + m).factorial ≤ r.factorial * (r + 1) ^ m * m.factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show r + (m + 1) = (r + m) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ, pow_succ]
    calc (r + m + 1) * (r + m).factorial ≤ ((r + 1) * (m + 1)) *
          (r.factorial * (r + 1) ^ m * m.factorial) :=
          Nat.mul_le_mul (by nlinarith) ih
      _ = _ := by ring

theorem prod_range_add_le (r m : ℕ) :
    ∏ i ∈ range r, (i + 1 + m) ≤ r.factorial * (r + 1) ^ m := by
  have h1 := prod_range_add_mul_factorial r m
  have h2 := factorial_add_le r m
  have hm := Nat.factorial_pos m
  have : (∏ i ∈ range r, (i + 1 + m)) * m.factorial ≤
      (r.factorial * (r + 1) ^ m) * m.factorial := by
    rw [h1]
    exact h2
  exact Nat.le_of_mul_le_mul_right this hm

theorem expectation_rowWeight_eq (F : (Fin r → Fin r → Fin 2) → ℝ) :
    expectation rowWeight F = (1 / 2) ^ (r * r) * ∑ X, F X := by
  rw [expectation, Finset.mul_sum]
  refine Finset.sum_congr rfl fun X _ => ?_
  congr 1
  simp only [rowWeight, rademacherWeight, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← pow_mul]

theorem gramDeterminant_eq_det_sq (X : Fin r → Fin r → Fin 2) :
    gramDeterminant X = (signMatrix X).det ^ 2 := by
  rw [gramDeterminant, det_mul, det_transpose, sq]

theorem sum_det_signMatrix_sq (r : ℕ) :
    ∑ X : Fin r → Fin r → Fin 2, (signMatrix X).det ^ 2 = 2 ^ (r * r) * r.factorial := by
  have h := expectation_gramDeterminant (le_refl r)
  have hs := prod_range_sub_eq (fun x => x) r
  rw [expectation_rowWeight_eq, hs] at h
  simp only [gramDeterminant_eq_det_sq] at h
  have hf : ∏ i ∈ range r, ((i : ℝ) + 1) = r.factorial := by
    simp only [← Finset.prod_range_add_one_eq_factorial, Nat.cast_prod, Nat.cast_add,
      Nat.cast_one]
  rw [hf] at h
  have h2 : (2 : ℝ) ^ (r * r) * (1 / 2) ^ (r * r) = 1 := by
    rw [← mul_pow]
    norm_num
  calc ∑ X : Fin r → Fin r → Fin 2, (signMatrix X).det ^ 2 =
      (2 : ℝ) ^ (r * r) * ((1 / 2) ^ (r * r) * ∑ X : Fin r → Fin r → Fin 2,
        (signMatrix X).det ^ 2) := by rw [← mul_assoc, h2, one_mul]
    _ = _ := by rw [h]

theorem sum_det_signMatrix_pow_le (r : ℕ) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ 4) :
    ∑ X : Fin r → Fin r → Fin 2, (signMatrix X).det ^ (2 * k) ≤
      2 ^ (r * r) * (r.factorial : ℝ) ^ k * ((r : ℝ) + 1) ^ (k * (k - 1)) := by
  have h := expectation_gramDeterminant_pow_le (le_refl r) hk1 hk
  rw [expectation_rowWeight_eq, Finset.prod_comm] at h
  simp only [gramDeterminant_eq_det_sq, ← pow_mul] at h
  have hb : ∏ t ∈ range k, ∏ i ∈ range r, ((r : ℝ) - i + 2 * t) ≤
      (r.factorial : ℝ) ^ k * ((r : ℝ) + 1) ^ (k * (k - 1)) := by
    have hk' : k * (k - 1) = ∑ t ∈ range k, 2 * t := by
      rw [← Finset.mul_sum, mul_comm 2, Finset.sum_range_id_mul_two]
    rw [hk', ← Finset.prod_pow_eq_pow_sum,
      show (r.factorial : ℝ) ^ k = ∏ t ∈ range k, (r.factorial : ℝ) by
        rw [Finset.prod_const, Finset.card_range], ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun t _ => ?_) fun t _ => ?_
    · have hs := prod_range_sub_eq (fun x => x + 2 * t) r
      rw [hs]
      exact Finset.prod_nonneg fun i _ => by positivity
    · have hs := prod_range_sub_eq (fun x => x + 2 * t) r
      rw [hs]
      have h := prod_range_add_le r (2 * t)
      have h' : ((∏ i ∈ range r, (i + 1 + 2 * t) : ℕ) : ℝ) ≤
          ((r.factorial * (r + 1) ^ (2 * t) : ℕ) : ℝ) := by exact_mod_cast h
      push_cast at h'
      exact h'
  have h2 : (2 : ℝ) ^ (r * r) * (1 / 2) ^ (r * r) = 1 := by
    rw [← mul_pow]
    norm_num
  calc ∑ X : Fin r → Fin r → Fin 2, (signMatrix X).det ^ (2 * k) =
      (2 : ℝ) ^ (r * r) * ((1 / 2) ^ (r * r) * ∑ X : Fin r → Fin r → Fin 2,
        (signMatrix X).det ^ (2 * k)) := by rw [← mul_assoc, h2, one_mul]
    _ ≤ (2 : ℝ) ^ (r * r) * ((r.factorial : ℝ) ^ k * ((r : ℝ) + 1) ^ (k * (k - 1))) :=
        mul_le_mul_of_nonneg_left (h.trans hb) (by positivity)
    _ = _ := by ring

end B0077
