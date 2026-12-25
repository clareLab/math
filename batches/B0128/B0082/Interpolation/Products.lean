module

public import B0082.Interpolation.Truncation
public import B0082.Group.Unipotent

@[expose] public section

namespace B0082

open MvPolynomial Matrix

variable {F : Type*} [Field F] [Fintype F] {m : ℕ}

local notation "A" => MvPolynomial (Fin 2) F

section Definitions

variable (F m) (h : ℕ)

noncomputable def telescopeFactor (k : ℕ) : GL (Fin 2) (Truncated A m) :=
  upperAt h (X 0 ^ Fintype.card F ^ k - X 0 ^ Fintype.card F ^ (k + 1)) *
    lowerAt (X 1 ^ Fintype.card F ^ k - X 1 ^ Fintype.card F ^ (k + 1))

noncomputable def factorRowConj (k : ℕ) : GL (Fin 2) (Truncated A m) :=
  upperAt h (X 0 ^ Fintype.card F ^ k) *
    lowerAt (X 1 ^ Fintype.card F ^ k - X 1 ^ Fintype.card F ^ (k + 1)) *
    upperAt h (-X 0 ^ Fintype.card F ^ k)

noncomputable def factorColumnConj (k : ℕ) : GL (Fin 2) (Truncated A m) :=
  lowerAt (X 1 ^ Fintype.card F ^ (k + 1)) *
    upperAt h (X 0 ^ Fintype.card F ^ k - X 0 ^ Fintype.card F ^ (k + 1)) *
    lowerAt (-X 1 ^ Fintype.card F ^ (k + 1))

noncomputable def telescopeProduct : ℕ → GL (Fin 2) (Truncated A m)
  | 0 => 1
  | k + 1 => telescopeFactor F m h k * telescopeProduct k

noncomputable def productRow : ℕ → GL (Fin 2) (Truncated A m)
  | 0 => 1
  | k + 1 => factorRowConj F m h k * productRow k

noncomputable def productColumn : ℕ → GL (Fin 2) (Truncated A m)
  | 0 => 1
  | k + 1 => factorColumnConj F m h k * productColumn k

end Definitions

section Maps

variable {R S : Type*} [CommRing R] [CommRing S]

noncomputable def glMap (m : ℕ) (f : R →+* S) :
    GL (Fin 2) (Truncated R m) →* GL (Fin 2) (Truncated S m) :=
  Units.map (Truncated.map f).mapMatrix.toMonoidHom

theorem coe_glMap (f : R →+* S) (g : GL (Fin 2) (Truncated R m)) :
    ((glMap m f g : GL (Fin 2) (Truncated S m)) : Matrix (Fin 2) (Fin 2) (Truncated S m)) =
      (Truncated.map f).mapMatrix (g : Matrix (Fin 2) (Fin 2) (Truncated R m)) :=
  rfl

theorem glMap_upperAt (f : R →+* S) (h : ℕ) (a : R) :
    glMap m f (upperAt h a) = upperAt h (f a) :=
  Units.ext (upperAt_map f h a)

theorem glMap_lowerAt (f : R →+* S) (a : R) : glMap m f (lowerAt a) = lowerAt (f a) :=
  Units.ext (lowerAt_map f a)

end Maps

variable {h : ℕ} (hfrob : ∀ a b : MvPolynomial (Fin 2) F, (a + b) ^ h = a ^ h + b ^ h)
  (hh : 0 < h)
include hfrob hh

omit [Fintype F] in
theorem upperAt_neg_mul (a : A) :
    (upperAt h (-a) * upperAt h a : GL (Fin 2) (Truncated A m)) = 1 := by
  rw [upperAt_mul (hfrob _ _), neg_add_cancel, upperAt_zero hh]

omit [Fintype F] in
theorem upperAt_mul_neg (a : A) :
    (upperAt h a * upperAt h (-a) : GL (Fin 2) (Truncated A m)) = 1 := by
  rw [upperAt_mul (hfrob _ _), add_neg_cancel, upperAt_zero hh]

theorem telescopeProduct_eq_row (K : ℕ) :
    telescopeProduct F m h K = upperAt h (-X 0 ^ Fintype.card F ^ K) * productRow F m h K *
      upperAt h (X 0) := by
  induction K with
  | zero =>
    simp only [telescopeProduct, productRow, pow_zero, pow_one, mul_one]
    exact (upperAt_neg_mul hfrob hh _).symm
  | succ K ih =>
    rw [telescopeProduct, productRow, ih]
    have hB : telescopeFactor F m h K = upperAt h (-X 0 ^ Fintype.card F ^ (K + 1)) *
        factorRowConj F m h K * upperAt h (X 0 ^ Fintype.card F ^ K) := by
      simp only [telescopeFactor, factorRowConj, mul_assoc]
      rw [upperAt_neg_mul hfrob hh, mul_one, ← mul_assoc, upperAt_mul (hfrob _ _)]
      congr 2
      ring
    rw [hB]
    simp only [mul_assoc]
    rw [← mul_assoc (upperAt h (X 0 ^ Fintype.card F ^ K)), upperAt_mul_neg hfrob hh, one_mul]

omit hfrob hh in
theorem telescopeProduct_eq_column (K : ℕ) :
    telescopeProduct F m h K = lowerAt (-X 1 ^ Fintype.card F ^ K) * productColumn F m h K *
      lowerAt (X 1) := by
  induction K with
  | zero =>
    simp only [telescopeProduct, productColumn, pow_zero, pow_one, mul_one, lowerAt_mul,
      neg_add_cancel, lowerAt_zero]
  | succ K ih =>
    rw [telescopeProduct, productColumn, ih]
    have hB : telescopeFactor F m h K = lowerAt (-X 1 ^ Fintype.card F ^ (K + 1)) *
        factorColumnConj F m h K * lowerAt (X 1 ^ Fintype.card F ^ K) := by
      simp only [telescopeFactor, factorColumnConj, mul_assoc, lowerAt_mul]
      rw [← mul_assoc (lowerAt _), lowerAt_mul, neg_add_cancel, lowerAt_zero, one_mul]
      congr 2
      ring
    rw [hB]
    simp only [mul_assoc]
    rw [← mul_assoc (lowerAt (X 1 ^ Fintype.card F ^ K)), lowerAt_mul, add_neg_cancel,
      lowerAt_zero, one_mul]

omit hfrob hh [Fintype F] in
theorem coe_upperAt (a : A) :
    ((upperAt h a : GL (Fin 2) (Truncated A m)) : Matrix (Fin 2) (Fin 2) (Truncated A m)) =
      1 + Matrix.single 0 1 (Truncated.const (a ^ h) * Truncated.var A m) :=
  rfl

omit hfrob hh [Fintype F] in
theorem coe_lowerAt (a : A) :
    ((lowerAt a : GL (Fin 2) (Truncated A m)) : Matrix (Fin 2) (Fin 2) (Truncated A m)) =
      1 + Matrix.single 1 0 (Truncated.const a * Truncated.var A m) :=
  rfl

omit hfrob hh [Fintype F] in
theorem isBoundedMatrix_upperAt {d : ℕ} {i j : Fin 2} {E : ℤ} (hE : 0 ≤ E) {a : A}
    (ha : IsBounded d i j E a) :
    IsBoundedMatrix d i j (h * E)
      ((upperAt h a : GL (Fin 2) (Truncated A m)) : Matrix (Fin 2) (Fin 2) (Truncated A m)) := by
  rw [coe_upperAt]
  refine (IsBoundedMatrix.one.mono (by positivity)).add (IsBoundedMatrix.single 0 1 ?_)
  have := (IsBoundedTruncated.const (m := m) (ha.pow h)).mul IsBoundedTruncated.var
  simpa using this

omit hfrob hh [Fintype F] in
theorem isBoundedMatrix_lowerAt {d : ℕ} {i j : Fin 2} {E : ℤ} (hE : 0 ≤ E) {a : A}
    (ha : IsBounded d i j E a) :
    IsBoundedMatrix d i j E
      ((lowerAt a : GL (Fin 2) (Truncated A m)) : Matrix (Fin 2) (Fin 2) (Truncated A m)) := by
  rw [coe_lowerAt]
  refine (IsBoundedMatrix.one.mono hE).add (IsBoundedMatrix.single 1 0 ?_)
  have := (IsBoundedTruncated.const (m := m) ha).mul IsBoundedTruncated.var
  simpa using this

omit hfrob hh in
theorem isBounded_sub_X_pow {i j : Fin 2} (hij : i ≠ j) (d k : ℕ) :
    IsBounded d i j (-(d * Fintype.card F ^ k : ℤ))
      (X j ^ Fintype.card F ^ k - X j ^ Fintype.card F ^ (k + 1) : A) := by
  have h1 := IsBounded.X_pow_right (F := F) (d := d) hij (Fintype.card F ^ k)
  have h2 := IsBounded.X_pow_right (F := F) (d := d) hij (Fintype.card F ^ (k + 1))
  refine (h1.mono (le_of_eq (by push_cast; ring))).sub (h2.mono ?_)
  have hQ : (Fintype.card F : ℤ) ^ k ≤ (Fintype.card F : ℤ) ^ (k + 1) :=
    pow_le_pow_right₀ (by exact_mod_cast Fintype.card_pos) (Nat.le_succ k)
  push_cast
  nlinarith [show (0 : ℤ) ≤ d by positivity]

theorem isBoundedMatrix_factorRowConj (k : ℕ) :
    IsBoundedMatrix (2 * h) 0 1 0 ((factorRowConj F m h k : GL (Fin 2) (Truncated A m)) :
      Matrix (Fin 2) (Fin 2) (Truncated A m)) := by
  have h1 : ((upperAt h (X 0 ^ Fintype.card F ^ k) : GL (Fin 2) (Truncated A m)) :
      Matrix (Fin 2) (Fin 2) (Truncated A m)) *
      ((upperAt h (-X 0 ^ Fintype.card F ^ k) : GL (Fin 2) (Truncated A m)) :
        Matrix (Fin 2) (Fin 2) (Truncated A m)) = 1 := by
    have := congrArg Units.val (upperAt_mul_neg hfrob hh (m := m) (X 0 ^ Fintype.card F ^ k))
    simpa only [Units.val_mul, Units.val_one] using this
  have hC : ((factorRowConj F m h k : GL (Fin 2) (Truncated A m)) :
      Matrix (Fin 2) (Fin 2) (Truncated A m)) =
      1 + ((upperAt h (X 0 ^ Fintype.card F ^ k) : GL (Fin 2) (Truncated A m)) :
        Matrix (Fin 2) (Fin 2) (Truncated A m)) *
        Matrix.single 1 0 (Truncated.const (m := m)
          (X 1 ^ Fintype.card F ^ k - X 1 ^ Fintype.card F ^ (k + 1) : A) * Truncated.var A m) *
        ((upperAt h (-X 0 ^ Fintype.card F ^ k) : GL (Fin 2) (Truncated A m)) :
          Matrix (Fin 2) (Fin 2) (Truncated A m)) := by
    rw [factorRowConj, Units.val_mul, Units.val_mul, coe_lowerAt, Matrix.mul_add,
      Matrix.mul_one, Matrix.add_mul, h1]
  rw [hC]
  have hs := isBounded_sub_X_pow (F := F) (i := 0) (j := 1) (by decide) (2 * h) k
  have hX := IsBounded.X_pow_left (F := F) (d := 2 * h) (i := 0) (j := 1) (by decide)
    (Fintype.card F ^ k)
  have hM := ((isBoundedMatrix_upperAt (m := m) (h := h) (Nat.cast_nonneg _) hX).mul
    (IsBoundedMatrix.single 1 0 ((IsBoundedTruncated.const (m := m) hs).mul
      IsBoundedTruncated.var))).mul
    (isBoundedMatrix_upperAt (m := m) (h := h) (Nat.cast_nonneg _) hX.neg)
  exact IsBoundedMatrix.one.add (hM.mono (le_of_eq (by push_cast; ring)))

omit hfrob hh in
theorem isBoundedMatrix_factorColumnConj (hq : h * h = Fintype.card F) (k : ℕ) :
    IsBoundedMatrix (2 * h) 1 0 0 ((factorColumnConj F m h k : GL (Fin 2) (Truncated A m)) :
      Matrix (Fin 2) (Fin 2) (Truncated A m)) := by
  have h1 : ((lowerAt (X 1 ^ Fintype.card F ^ (k + 1)) : GL (Fin 2) (Truncated A m)) :
      Matrix (Fin 2) (Fin 2) (Truncated A m)) *
      ((lowerAt (-X 1 ^ Fintype.card F ^ (k + 1)) : GL (Fin 2) (Truncated A m)) :
        Matrix (Fin 2) (Fin 2) (Truncated A m)) = 1 := by
    have := congrArg Units.val (lowerAt_mul (m := m) (X 1 ^ Fintype.card F ^ (k + 1) : A)
      (-X 1 ^ Fintype.card F ^ (k + 1)))
    simpa only [Units.val_mul, add_neg_cancel, lowerAt_zero, Units.val_one] using this
  have hC : ((factorColumnConj F m h k : GL (Fin 2) (Truncated A m)) :
      Matrix (Fin 2) (Fin 2) (Truncated A m)) =
      1 + ((lowerAt (X 1 ^ Fintype.card F ^ (k + 1)) : GL (Fin 2) (Truncated A m)) :
        Matrix (Fin 2) (Fin 2) (Truncated A m)) *
        Matrix.single 0 1 (Truncated.const (m := m)
          ((X 0 ^ Fintype.card F ^ k - X 0 ^ Fintype.card F ^ (k + 1) : A) ^ h) *
            Truncated.var A m) *
        ((lowerAt (-X 1 ^ Fintype.card F ^ (k + 1)) : GL (Fin 2) (Truncated A m)) :
          Matrix (Fin 2) (Fin 2) (Truncated A m)) := by
    rw [factorColumnConj, Units.val_mul, Units.val_mul, coe_upperAt, Matrix.mul_add,
      Matrix.mul_one, Matrix.add_mul, h1]
  rw [hC]
  have hs := (isBounded_sub_X_pow (F := F) (i := 1) (j := 0) (by decide) (2 * h) k).pow h
  have hY := IsBounded.X_pow_left (F := F) (d := 2 * h) (i := 1) (j := 0) (by decide)
    (Fintype.card F ^ (k + 1))
  have hM := ((isBoundedMatrix_lowerAt (m := m) (Nat.cast_nonneg _) hY).mul
    (IsBoundedMatrix.single 0 1 ((IsBoundedTruncated.const (m := m) hs).mul
      IsBoundedTruncated.var))).mul
    (isBoundedMatrix_lowerAt (m := m) (Nat.cast_nonneg _) hY.neg)
  have hq' : (h : ℤ) * h = Fintype.card F := by exact_mod_cast hq
  refine IsBoundedMatrix.one.add (hM.mono (le_of_eq ?_))
  push_cast
  rw [pow_succ]
  linear_combination (-(2 : ℤ) * Fintype.card F ^ k) * hq'

variable (hfrobQ : ∀ k (a b : MvPolynomial (Fin 2) F),
  (a + b) ^ Fintype.card F ^ k = a ^ Fintype.card F ^ k +
  b ^ Fintype.card F ^ k)
include hfrobQ

omit hfrob hh in
theorem shift_X_pow_self (i : Fin 2) (t : F) (k : ℕ) :
    shift i t (X i ^ Fintype.card F ^ k) = X i ^ Fintype.card F ^ k + C t := by
  rw [map_pow, shift_X_self, hfrobQ, ← C_pow, FiniteField.pow_card_pow]

omit hfrob hh hfrobQ [Fintype F] in
theorem shift_X_pow_ne {i j : Fin 2} (hij : j ≠ i) (t : F) (n : ℕ) :
    shift i t (X j ^ n : A) = X j ^ n := by
  rw [map_pow, shift_X_ne hij]

omit hh in
theorem glMap_shift_factorRowConj (t : F) (k : ℕ) :
    glMap m (shift 0 t).toRingHom (factorRowConj F m h k) =
      upperAt h (C t) * factorRowConj F m h k * upperAt h (-C t) := by
  have e1 : (upperAt h (X 0 ^ Fintype.card F ^ k + C t) : GL (Fin 2) (Truncated A m)) =
      upperAt h (C t) * upperAt h (X 0 ^ Fintype.card F ^ k) := by
    rw [upperAt_mul (hfrob _ _), add_comm]
  have e2 : (upperAt h (-(X 0 ^ Fintype.card F ^ k + C t)) : GL (Fin 2) (Truncated A m)) =
      upperAt h (-X 0 ^ Fintype.card F ^ k) * upperAt h (-C t) := by
    rw [upperAt_mul (hfrob _ _), neg_add]
  simp only [factorRowConj, map_mul, glMap_upperAt, glMap_lowerAt, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, map_neg, map_sub, shift_X_pow_self hfrobQ,
    shift_X_pow_ne (show (1 : Fin 2) ≠ 0 by decide)]
  rw [e1, e2]
  simp only [mul_assoc]

theorem glMap_shift_productRow (t : F) (K : ℕ) :
    glMap m (shift 0 t).toRingHom (productRow F m h K) =
      upperAt h (C t) * productRow F m h K * upperAt h (-C t) := by
  induction K with
  | zero => simp only [productRow, map_one, mul_one, upperAt_mul_neg hfrob hh]
  | succ K ih =>
    rw [productRow, map_mul, ih, glMap_shift_factorRowConj hfrob hfrobQ]
    simp only [mul_assoc]
    rw [← mul_assoc (upperAt h (-C t)), upperAt_neg_mul hfrob hh, one_mul]

theorem glMap_shift_rowInterpolant (t : F) (K : ℕ) :
    glMap m (shift 0 t).toRingHom (productRow F m h K * upperAt h (X 0)) =
      upperAt h (C t) * (productRow F m h K * upperAt h (X 0)) := by
  rw [map_mul, glMap_shift_productRow hfrob hh hfrobQ, glMap_upperAt]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, shift_X_self, mul_assoc]
  rw [upperAt_mul (hfrob _ _), show -C t + (X 0 + C t) = (X 0 : A) by ring]

omit hfrob hh in
theorem glMap_shift_factorColumnConj (t : F) (k : ℕ) :
    glMap m (shift 1 t).toRingHom (factorColumnConj F m h k) =
      lowerAt (C t) * factorColumnConj F m h k * lowerAt (-C t) := by
  have e1 : (lowerAt (X 1 ^ Fintype.card F ^ (k + 1) + C t) : GL (Fin 2) (Truncated A m)) =
      lowerAt (C t) * lowerAt (X 1 ^ Fintype.card F ^ (k + 1)) := by
    rw [lowerAt_mul, add_comm]
  have e2 : (lowerAt (-(X 1 ^ Fintype.card F ^ (k + 1) + C t)) : GL (Fin 2) (Truncated A m)) =
      lowerAt (-X 1 ^ Fintype.card F ^ (k + 1)) * lowerAt (-C t) := by
    rw [lowerAt_mul, neg_add]
  simp only [factorColumnConj, map_mul, glMap_upperAt, glMap_lowerAt, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, map_neg, map_sub, shift_X_pow_self hfrobQ,
    shift_X_pow_ne (show (0 : Fin 2) ≠ 1 by decide)]
  rw [e1, e2]
  simp only [mul_assoc]

omit hfrob hh in
theorem glMap_shift_productColumn (t : F) (K : ℕ) :
    glMap m (shift 1 t).toRingHom (productColumn F m h K) =
      lowerAt (C t) * productColumn F m h K * lowerAt (-C t) := by
  induction K with
  | zero => simp only [productColumn, map_one, mul_one, lowerAt_mul, add_neg_cancel, lowerAt_zero]
  | succ K ih =>
    rw [productColumn, map_mul, ih, glMap_shift_factorColumnConj hfrobQ]
    simp only [mul_assoc]
    rw [← mul_assoc (lowerAt (-C t)), lowerAt_mul, neg_add_cancel, lowerAt_zero, one_mul]

omit hfrob hh in
theorem glMap_shift_columnInterpolant (t : F) (K : ℕ) :
    glMap m (shift 1 t).toRingHom (productColumn F m h K * lowerAt (X 1)) =
      lowerAt (C t) * (productColumn F m h K * lowerAt (X 1)) := by
  rw [map_mul, glMap_shift_productColumn hfrobQ, glMap_lowerAt]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, shift_X_self, mul_assoc]
  rw [lowerAt_mul, show -C t + (X 1 + C t) = (X 1 : A) by ring]

omit hfrob hfrobQ in
theorem glMap_eval_telescopeProduct (K : ℕ) :
    glMap m (MvPolynomial.eval (0 : Fin 2 → F)) (telescopeProduct F m h K) = 1 := by
  induction K with
  | zero => simp [telescopeProduct]
  | succ K ih =>
    rw [telescopeProduct, map_mul, ih, mul_one, telescopeFactor, map_mul, glMap_upperAt,
      glMap_lowerAt]
    simp only [map_sub, map_pow, eval_X, Pi.zero_apply]
    rw [zero_pow (pow_ne_zero _ Fintype.card_ne_zero),
      zero_pow (pow_ne_zero _ Fintype.card_ne_zero),
      sub_zero, upperAt_zero hh, lowerAt_zero, one_mul]

omit hfrob hh hfrobQ [Fintype F] in
theorem mem_coeffIdeal_single_mul {J : Ideal A} {c : A} (hc : c ∈ J) (a' b' : Fin 2)
    (N : Matrix (Fin 2) (Fin 2) (Truncated A m)) (a b : Fin 2) :
    ((Matrix.single a' b' (Truncated.const c * Truncated.var A m) :
      Matrix (Fin 2) (Fin 2) (Truncated A m)) * N) a b ∈
      Truncated.coeffIdeal J := by
  rw [Matrix.mul_apply]
  refine Ideal.sum_mem _ fun l _ => ?_
  rw [Matrix.single_apply]
  split_ifs
  · rw [mul_assoc]
    exact Truncated.coeffIdeal_mono ((Ideal.span_singleton_le_iff_mem J).2 hc)
      (Truncated.const_mul_mem_coeffIdeal c _)
  · rw [zero_mul]
    exact Ideal.zero_mem _

omit hfrob hh hfrobQ [Fintype F] in
theorem X_pow_mem_span {k : Fin 2} {P n : ℕ} (hP : P ≤ n) :
    (X k ^ n : A) ∈ Ideal.span {X 0 ^ P, X 1 ^ P} := by
  rw [show n = P + (n - P) by omega, pow_add]
  refine Ideal.mul_mem_right _ _ (Ideal.subset_span ?_)
  fin_cases k <;> simp

omit hfrobQ in
theorem rowInterpolant_sub_telescopeProduct {P K : ℕ} (hP : P ≤ Fintype.card F ^ K * h)
    (a b : Fin 2) :
    (((productRow F m h K * upperAt h (X 0) : GL (Fin 2) (Truncated A m)) :
      Matrix (Fin 2) (Fin 2) (Truncated A m)) -
      ((telescopeProduct F m h K : GL (Fin 2) (Truncated A m)) :
        Matrix (Fin 2) (Fin 2) (Truncated A m))) a b ∈
      Truncated.coeffIdeal (Ideal.span {X 0 ^ P, X 1 ^ P}) := by
  rw [telescopeProduct_eq_row hfrob hh K]
  simp only [Units.val_mul]
  rw [mul_assoc (((upperAt h (-X 0 ^ Fintype.card F ^ K) : GL (Fin 2) (Truncated A m)) :
    Matrix (Fin 2) (Fin 2) (Truncated A m))),
    coe_upperAt (h := h) (m := m) (-X 0 ^ Fintype.card F ^ K), Matrix.add_mul, Matrix.one_mul,
    sub_add_cancel_left, Matrix.neg_apply]
  refine neg_mem (mem_coeffIdeal_single_mul ?_ 0 1 _ a b)
  rw [neg_pow, ← pow_mul]
  exact Ideal.mul_mem_left _ _ (X_pow_mem_span hP)

omit hfrob hh hfrobQ in
theorem columnInterpolant_sub_telescopeProduct {P K : ℕ} (hP : P ≤ Fintype.card F ^ K)
    (a b : Fin 2) :
    (((productColumn F m h K * lowerAt (X 1) : GL (Fin 2) (Truncated A m)) :
      Matrix (Fin 2) (Fin 2) (Truncated A m)) -
      ((telescopeProduct F m h K : GL (Fin 2) (Truncated A m)) :
        Matrix (Fin 2) (Fin 2) (Truncated A m))) a b ∈
      Truncated.coeffIdeal (Ideal.span {X 0 ^ P, X 1 ^ P}) := by
  rw [telescopeProduct_eq_column K]
  simp only [Units.val_mul]
  rw [mul_assoc (((lowerAt (-X 1 ^ Fintype.card F ^ K) : GL (Fin 2) (Truncated A m)) :
    Matrix (Fin 2) (Fin 2) (Truncated A m))),
    coe_lowerAt (m := m) (-X 1 ^ Fintype.card F ^ K), Matrix.add_mul, Matrix.one_mul,
    sub_add_cancel_left, Matrix.neg_apply]
  refine neg_mem (mem_coeffIdeal_single_mul ?_ 1 0 _ a b)
  exact neg_mem (X_pow_mem_span hP)

end B0082
