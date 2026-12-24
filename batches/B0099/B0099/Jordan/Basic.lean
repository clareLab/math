module

public import B0099.Rank.Inequalities
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly

@[expose] public section

namespace B0099

abbrev JordanBasis (r q : ℕ) : Type :=
  {x : Fin r × Fin q × Fin (2 * q) // x.2.2.val < 2 * (x.2.1.val + 1)}

section

variable {r q : ℕ}

def weight (x : JordanBasis r q) : ℤ := (x.1.2.2.val : ℤ) - (x.1.2.1.val + 1)

theorem weight_eq (x : JordanBasis r q) :
    weight x = (x.1.2.2.val : ℤ) - (x.1.2.1.val + 1) := rfl

theorem jordanBasis_ext_iff {x y : JordanBasis r q} :
    x = y ↔ x.1.1 = y.1.1 ∧ x.1.2.1.val = y.1.2.1.val ∧ x.1.2.2.val = y.1.2.2.val := by
  simp only [Subtype.ext_iff, Prod.ext_iff, Fin.ext_iff]

def basisIndex (c : Fin r) (i t : ℕ) (hi : i < q) (ht : t < 2 * (i + 1)) : JordanBasis r q :=
  ⟨(c, ⟨i, hi⟩, ⟨t, by omega⟩), ht⟩

@[simp]
theorem basisIndex_copy (c : Fin r) (i t : ℕ) (hi : i < q) (ht : t < 2 * (i + 1)) :
    (basisIndex c i t hi ht).1.1 = c := rfl

@[simp]
theorem basisIndex_block (c : Fin r) (i t : ℕ) (hi : i < q) (ht : t < 2 * (i + 1)) :
    (basisIndex c i t hi ht).1.2.1.val = i := rfl

@[simp]
theorem basisIndex_position (c : Fin r) (i t : ℕ) (hi : i < q) (ht : t < 2 * (i + 1)) :
    (basisIndex c i t hi ht).1.2.2.val = t := rfl

@[simp]
theorem weight_basisIndex (c : Fin r) (i t : ℕ) (hi : i < q) (ht : t < 2 * (i + 1)) :
    weight (basisIndex c i t hi ht) = (t : ℤ) - (i + 1) := rfl

theorem exists_pred {x : JordanBasis r q} (h : 1 ≤ x.1.2.2.val) :
    ∃ y : JordanBasis r q,
      y.1.1 = x.1.1 ∧ y.1.2.1.val = x.1.2.1.val ∧ y.1.2.2.val + 1 = x.1.2.2.val := by
  have := x.2
  exact ⟨basisIndex x.1.1 x.1.2.1.val (x.1.2.2.val - 1) x.1.2.1.isLt (by omega), rfl, rfl,
    show x.1.2.2.val - 1 + 1 = x.1.2.2.val by omega⟩

theorem exists_succ {x : JordanBasis r q} (h : x.1.2.2.val + 1 < 2 * (x.1.2.1.val + 1)) :
    ∃ y : JordanBasis r q,
      y.1.1 = x.1.1 ∧ y.1.2.1.val = x.1.2.1.val ∧ y.1.2.2.val = x.1.2.2.val + 1 :=
  ⟨basisIndex x.1.1 x.1.2.1.val (x.1.2.2.val + 1) x.1.2.1.isLt h, rfl, rfl, rfl⟩

def reflection (x : JordanBasis r q) : JordanBasis r q :=
  basisIndex x.1.1 x.1.2.1.val (2 * x.1.2.1.val + 1 - x.1.2.2.val) x.1.2.1.isLt (by omega)

theorem reflection_coord (x : JordanBasis r q) :
    (reflection x).1.1 = x.1.1 ∧ (reflection x).1.2.1.val = x.1.2.1.val ∧
      (reflection x).1.2.2.val = 2 * x.1.2.1.val + 1 - x.1.2.2.val :=
  ⟨rfl, rfl, rfl⟩

theorem reflection_reflection (x : JordanBasis r q) : reflection (reflection x) = x := by
  have := x.2
  rw [jordanBasis_ext_iff]
  exact ⟨rfl, rfl,
    show 2 * x.1.2.1.val + 1 - (2 * x.1.2.1.val + 1 - x.1.2.2.val) = x.1.2.2.val by omega⟩

theorem weight_reflection (x : JordanBasis r q) : weight (reflection x) = -1 - weight x := by
  have := x.2
  obtain ⟨-, h2, h3⟩ := reflection_coord x
  rw [weight_eq, weight_eq, h2, h3]
  omega

def reflectionEquiv : JordanBasis r q ≃ JordanBasis r q :=
  ⟨reflection, reflection, reflection_reflection, reflection_reflection⟩

theorem reflectionEquiv_apply (x : JordanBasis r q) : reflectionEquiv x = reflection x := rfl

theorem two_mul_card_negativeWeight :
    2 * Fintype.card {x : JordanBasis r q // weight x < 0} = Fintype.card (JordanBasis r q) := by
  have h1 : Fintype.card {x : JordanBasis r q // ¬weight x < 0} =
      Fintype.card (JordanBasis r q) - Fintype.card {x : JordanBasis r q // weight x < 0} :=
    Fintype.card_subtype_compl _
  have h2 : Fintype.card {x : JordanBasis r q // ¬weight x < 0} =
      Fintype.card {x : JordanBasis r q // weight x < 0} :=
    Fintype.card_congr (reflectionEquiv.subtypeEquiv fun x => by
      show ¬weight x < 0 ↔ weight (reflection x) < 0
      rw [weight_reflection]
      omega)
  have h3 : Fintype.card {x : JordanBasis r q // weight x < 0} ≤
      Fintype.card (JordanBasis r q) :=
    Fintype.card_subtype_le _
  omega

theorem sum_range_two_mul_succ (n : ℕ) :
    ∑ i ∈ Finset.range n, 2 * (i + 1) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

def jordanBasisEquiv : JordanBasis r q ≃ Fin r × Σ i : Fin q, Fin (2 * (i.val + 1)) where
  toFun x := (x.1.1, ⟨x.1.2.1, ⟨x.1.2.2.val, x.2⟩⟩)
  invFun y := ⟨(y.1, y.2.1, ⟨y.2.2.val, by have := y.2.2.isLt; have := y.2.1.isLt; omega⟩),
    y.2.2.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem card_jordanBasis : Fintype.card (JordanBasis r q) = r * q * (q + 1) := by
  rw [Fintype.card_congr jordanBasisEquiv, Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => 2 * (i + 1)) q, sum_range_two_mul_succ, mul_assoc]

end

variable (r q : ℕ) (F : Type*) [Field F]

def shiftMatrix (e : JordanBasis r q → Prop) [DecidablePred e] :
    Matrix (JordanBasis r q) (JordanBasis r q) F :=
  Matrix.of fun x y => if x.1.1 = y.1.1 ∧ x.1.2.1.val = y.1.2.1.val ∧
    x.1.2.2.val = y.1.2.2.val + 1 ∧ e y then 1 else 0

def jordanMatrix : Matrix (JordanBasis r q) (JordanBasis r q) F :=
  shiftMatrix r q F fun _ => True

def truncatedJordanMatrix : Matrix (JordanBasis r q) (JordanBasis r q) F :=
  shiftMatrix r q F fun y => weight y ≠ -1

def weightPreservingMatrix : Matrix (JordanBasis r q) (JordanBasis r q) F :=
  Matrix.of fun x y => if x.1.1 = y.1.1 ∧ weight x = weight y then
    (if weight x < 0 then (if y.1.2.1.val < x.1.2.1.val then 1 else 0)
      else if x.1.2.1.val ≤ y.1.2.1.val then -1 else 0) else 0

def negOddBlockProjection : Matrix (JordanBasis r q) (JordanBasis r q) F :=
  Matrix.of fun x y => if x.1.1 = y.1.1 ∧ x.1.2.1.val = y.1.2.1.val ∧
    x.1.2.2.val = y.1.2.2.val ∧ x.1.2.1.val % 2 = 1 then -1 else 0

variable {r q F}

theorem weightPreservingMatrix_apply (x y : JordanBasis r q) :
    weightPreservingMatrix r q F x y = if x.1.1 = y.1.1 ∧ weight x = weight y then
      (if weight x < 0 then (if y.1.2.1.val < x.1.2.1.val then 1 else 0)
        else if x.1.2.1.val ≤ y.1.2.1.val then -1 else 0) else 0 := rfl

theorem negOddBlockProjection_apply (x y : JordanBasis r q) :
    negOddBlockProjection r q F x y = if x.1.1 = y.1.1 ∧ x.1.2.1.val = y.1.2.1.val ∧
      x.1.2.2.val = y.1.2.2.val ∧ x.1.2.1.val % 2 = 1 then -1 else 0 := rfl

theorem weightPreservingMatrix_ne_zero {x y : JordanBasis r q}
    (h : weightPreservingMatrix r q F x y ≠ 0) :
    x.1.1 = y.1.1 ∧ weight x = weight y ∧
      (weight x < 0 ∧ y.1.2.1.val < x.1.2.1.val ∨ 0 ≤ weight x ∧ x.1.2.1.val ≤ y.1.2.1.val) := by
  rw [weightPreservingMatrix_apply] at h
  by_cases h1 : x.1.1 = y.1.1 ∧ weight x = weight y
  · rw [ite_eq_left h1] at h
    refine ⟨h1.1, h1.2, ?_⟩
    by_cases h2 : weight x < 0
    · rw [ite_eq_left h2] at h
      by_cases h3 : y.1.2.1.val < x.1.2.1.val
      · exact Or.inl ⟨h2, h3⟩
      · rw [ite_eq_right h3] at h
        exact absurd rfl h
    · rw [ite_eq_right h2] at h
      by_cases h3 : x.1.2.1.val ≤ y.1.2.1.val
      · exact Or.inr ⟨by omega, h3⟩
      · rw [ite_eq_right h3] at h
        exact absurd rfl h
  · rw [ite_eq_right h1] at h
    exact absurd rfl h

theorem negOddBlockProjection_ne_zero {x y : JordanBasis r q}
    (h : negOddBlockProjection r q F x y ≠ 0) :
    x.1.1 = y.1.1 ∧ x.1.2.1.val = y.1.2.1.val ∧ x.1.2.2.val = y.1.2.2.val ∧
      x.1.2.1.val % 2 = 1 := by
  rw [negOddBlockProjection_apply] at h
  by_cases h1 : x.1.1 = y.1.1 ∧ x.1.2.1.val = y.1.2.1.val ∧ x.1.2.2.val = y.1.2.2.val ∧
      x.1.2.1.val % 2 = 1
  · exact h1
  · rw [ite_eq_right h1] at h
    exact absurd rfl h

section

variable (e : JordanBasis r q → Prop) [DecidablePred e]
  (M : Matrix (JordanBasis r q) (JordanBasis r q) F)

theorem shiftMatrix_mul_apply_of_pred {x x' : JordanBasis r q}
    (h : x'.1.1 = x.1.1 ∧ x'.1.2.1.val = x.1.2.1.val ∧ x'.1.2.2.val + 1 = x.1.2.2.val)
    (he : e x') (y : JordanBasis r q) : (shiftMatrix r q F e * M) x y = M x' y := by
  obtain ⟨g1, g2, g3⟩ := h
  rw [Matrix.mul_apply, Finset.sum_eq_single x']
  · rw [shiftMatrix, Matrix.of_apply, ite_eq_left ⟨g1.symm, g2.symm, g3.symm, he⟩, one_mul]
  · intro k _ hk
    rw [shiftMatrix, Matrix.of_apply, ite_eq_right, zero_mul]
    rintro ⟨h1, h2, h3, -⟩
    exact hk (jordanBasis_ext_iff.mpr ⟨h1.symm.trans g1.symm, by omega, by omega⟩)
  · intro hx
    exact absurd (Finset.mem_univ x') hx

theorem shiftMatrix_mul_apply_eq_zero {x : JordanBasis r q}
    (h : ∀ k : JordanBasis r q, k.1.1 = x.1.1 → k.1.2.1.val = x.1.2.1.val →
      k.1.2.2.val + 1 = x.1.2.2.val → ¬e k) (y : JordanBasis r q) :
    (shiftMatrix r q F e * M) x y = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [shiftMatrix, Matrix.of_apply, ite_eq_right, zero_mul]
  rintro ⟨h1, h2, h3, he⟩
  exact h k h1.symm h2.symm h3.symm he

theorem mul_shiftMatrix_apply_of_succ (x : JordanBasis r q) {y y' : JordanBasis r q}
    (h : y'.1.1 = y.1.1 ∧ y'.1.2.1.val = y.1.2.1.val ∧ y'.1.2.2.val = y.1.2.2.val + 1)
    (he : e y) : (M * shiftMatrix r q F e) x y = M x y' := by
  obtain ⟨g1, g2, g3⟩ := h
  rw [Matrix.mul_apply, Finset.sum_eq_single y']
  · rw [shiftMatrix, Matrix.of_apply, ite_eq_left ⟨g1, g2, g3, he⟩, mul_one]
  · intro k _ hk
    rw [shiftMatrix, Matrix.of_apply, ite_eq_right, mul_zero]
    rintro ⟨h1, h2, h3, -⟩
    exact hk (jordanBasis_ext_iff.mpr ⟨h1.trans g1.symm, by omega, by omega⟩)
  · intro hy
    exact absurd (Finset.mem_univ y') hy

theorem mul_shiftMatrix_apply_eq_zero (x : JordanBasis r q) {y : JordanBasis r q}
    (h : ¬e y ∨ y.1.2.2.val + 1 = 2 * (y.1.2.1.val + 1)) :
    (M * shiftMatrix r q F e) x y = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [shiftMatrix, Matrix.of_apply, ite_eq_right, mul_zero]
  rintro ⟨-, h2, h3, he⟩
  have := k.2
  rcases h with h | h
  · exact h he
  · omega

end

section

variable (M : Matrix (JordanBasis r q) (JordanBasis r q) F)

theorem jordanMatrix_mul_apply_of_pred {x x' : JordanBasis r q}
    (h : x'.1.1 = x.1.1 ∧ x'.1.2.1.val = x.1.2.1.val ∧ x'.1.2.2.val + 1 = x.1.2.2.val)
    (y : JordanBasis r q) : (jordanMatrix r q F * M) x y = M x' y :=
  shiftMatrix_mul_apply_of_pred (fun _ => True) M h trivial y

theorem jordanMatrix_mul_apply_of_zero {x : JordanBasis r q} (h : x.1.2.2.val = 0)
    (y : JordanBasis r q) : (jordanMatrix r q F * M) x y = 0 :=
  shiftMatrix_mul_apply_eq_zero (fun _ => True) M (fun _ _ _ h3 _ => by omega) y

theorem mul_jordanMatrix_apply_of_succ (x : JordanBasis r q) {y y' : JordanBasis r q}
    (h : y'.1.1 = y.1.1 ∧ y'.1.2.1.val = y.1.2.1.val ∧ y'.1.2.2.val = y.1.2.2.val + 1) :
    (M * jordanMatrix r q F) x y = M x y' :=
  mul_shiftMatrix_apply_of_succ (fun _ => True) M x h trivial

theorem mul_jordanMatrix_apply_of_last (x : JordanBasis r q) {y : JordanBasis r q}
    (h : y.1.2.2.val + 1 = 2 * (y.1.2.1.val + 1)) : (M * jordanMatrix r q F) x y = 0 :=
  mul_shiftMatrix_apply_eq_zero (fun _ => True) M x (Or.inr h)

end

theorem jordanMatrix_pow_apply (m : ℕ) (x y : JordanBasis r q) :
    (jordanMatrix r q F ^ m) x y = if x.1.1 = y.1.1 ∧ x.1.2.1.val = y.1.2.1.val ∧
      x.1.2.2.val = y.1.2.2.val + m then 1 else 0 := by
  induction m generalizing x with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    refine if_congr ?_ rfl rfl
    rw [jordanBasis_ext_iff, Nat.add_zero]
  | succ m ih =>
    rw [pow_succ']
    by_cases ht : 1 ≤ x.1.2.2.val
    · obtain ⟨x', h1, h2, h3⟩ := exists_pred ht
      rw [jordanMatrix_mul_apply_of_pred _ ⟨h1, h2, h3⟩, ih, h1]
      refine if_congr ?_ rfl rfl
      constructor
      · rintro ⟨a, b, c⟩
        exact ⟨a, by omega, by omega⟩
      · rintro ⟨a, b, c⟩
        exact ⟨a, by omega, by omega⟩
    · rw [jordanMatrix_mul_apply_of_zero _ (by omega), ite_eq_right]
      rintro ⟨-, -, h⟩
      omega

theorem jordanMatrix_pow_eq_zero : jordanMatrix r q F ^ (2 * q) = 0 := by
  ext x y
  rw [jordanMatrix_pow_apply, Matrix.zero_apply, ite_eq_right]
  rintro ⟨-, -, h⟩
  have := x.1.2.2.isLt
  omega

theorem jordanMatrix_pow_ne_zero (hr : 1 ≤ r) (hq : 1 ≤ q) :
    jordanMatrix r q F ^ (2 * q - 1) ≠ 0 := by
  intro h
  have h1 := congrFun (congrFun h
    (basisIndex ⟨0, hr⟩ (q - 1) (2 * q - 1) (by omega) (by omega)))
    (basisIndex ⟨0, hr⟩ (q - 1) 0 (by omega) (by omega))
  rw [jordanMatrix_pow_apply, Matrix.zero_apply, ite_eq_left] at h1
  · exact one_ne_zero h1
  · exact ⟨rfl, rfl, show 2 * q - 1 = 0 + (2 * q - 1) by omega⟩

theorem minpoly_jordanMatrix (hr : 1 ≤ r) (hq : 1 ≤ q) :
    minpoly F (jordanMatrix r q F) = Polynomial.X ^ (2 * q) := by
  have hdvd : minpoly F (jordanMatrix r q F) ∣ Polynomial.X ^ (2 * q) :=
    minpoly.dvd F _ (by rw [map_pow, Polynomial.aeval_X, jordanMatrix_pow_eq_zero])
  obtain ⟨k, hk, hassoc⟩ := (dvd_prime_pow Polynomial.prime_X _).mp hdvd
  have heq : minpoly F (jordanMatrix r q F) = Polynomial.X ^ k :=
    Polynomial.eq_of_monic_of_associated (minpoly.monic (Matrix.isIntegral _))
      (Polynomial.monic_X_pow k) hassoc
  have hzero : jordanMatrix r q F ^ k = 0 := by
    have := minpoly.aeval F (jordanMatrix r q F)
    rwa [heq, map_pow, Polynomial.aeval_X] at this
  rw [heq]
  by_contra hne
  have hlt : k < 2 * q := lt_of_le_of_ne hk fun h => hne (by rw [h])
  apply jordanMatrix_pow_ne_zero (F := F) hr hq
  rw [show 2 * q - 1 = k + (2 * q - 1 - k) by omega, pow_add, hzero, zero_mul]

theorem jordanMatrix_commutator_apply (x y : JordanBasis r q) :
    (jordanMatrix r q F * weightPreservingMatrix r q F -
      weightPreservingMatrix r q F * jordanMatrix r q F) x y =
      if x.1.1 = y.1.1 ∧ weight x = 0 ∧ weight y = -1 then 1 else 0 := by
  have hx := x.2
  have hy := y.2
  have hwx := weight_eq x
  have hwy := weight_eq y
  rw [Matrix.sub_apply]
  have e1 : (jordanMatrix r q F * weightPreservingMatrix r q F) x y =
      if 1 ≤ x.1.2.2.val ∧ x.1.1 = y.1.1 ∧ weight x = weight y + 1 then
        (if weight y < 0 then (if y.1.2.1.val < x.1.2.1.val then 1 else 0)
          else if x.1.2.1.val ≤ y.1.2.1.val then -1 else 0) else 0 := by
    by_cases ht : 1 ≤ x.1.2.2.val
    · obtain ⟨x', h1, h2, h3⟩ := exists_pred ht
      have hw : weight x' = weight x - 1 := by rw [weight_eq x', hwx]; omega
      rw [jordanMatrix_mul_apply_of_pred _ ⟨h1, h2, h3⟩, weightPreservingMatrix_apply, h1, h2]
      by_cases hc : x.1.1 = y.1.1
      · simp only [hc, ht, true_and]
        split_ifs <;> first | rfl | omega
      · simp [hc]
    · rw [jordanMatrix_mul_apply_of_zero _ (by omega)]
      exact Eq.symm (ite_eq_right fun h => ht h.1)
  have e2 : (weightPreservingMatrix r q F * jordanMatrix r q F) x y =
      if y.1.2.2.val + 1 < 2 * (y.1.2.1.val + 1) ∧ x.1.1 = y.1.1 ∧ weight x = weight y + 1 then
        (if weight x < 0 then (if y.1.2.1.val < x.1.2.1.val then 1 else 0)
          else if x.1.2.1.val ≤ y.1.2.1.val then -1 else 0) else 0 := by
    by_cases hs : y.1.2.2.val + 1 < 2 * (y.1.2.1.val + 1)
    · obtain ⟨y', h1, h2, h3⟩ := exists_succ hs
      have hw : weight y' = weight y + 1 := by rw [weight_eq y', hwy]; omega
      rw [mul_jordanMatrix_apply_of_succ _ x ⟨h1, h2, h3⟩, weightPreservingMatrix_apply, h1, h2, hw]
      by_cases hc : x.1.1 = y.1.1
      · simp only [hc, hs, true_and]
      · simp [hc]
    · rw [mul_jordanMatrix_apply_of_last _ x (by omega)]
      exact Eq.symm (ite_eq_right fun h => hs h.1)
  rw [e1, e2]
  by_cases hc : x.1.1 = y.1.1
  · simp only [hc, true_and]
    split_ifs <;> first | omega | simp
  · simp [hc]

theorem truncatedJordanMatrix_commute :
    truncatedJordanMatrix r q F * weightPreservingMatrix r q F =
      weightPreservingMatrix r q F * truncatedJordanMatrix r q F := by
  ext x y
  have hx := x.2
  have hy := y.2
  have hwx := weight_eq x
  have hwy := weight_eq y
  have e1 : (truncatedJordanMatrix r q F * weightPreservingMatrix r q F) x y =
      if 1 ≤ x.1.2.2.val ∧ weight x ≠ 0 ∧ x.1.1 = y.1.1 ∧ weight x = weight y + 1 then
        (if weight y < 0 then (if y.1.2.1.val < x.1.2.1.val then 1 else 0)
          else if x.1.2.1.val ≤ y.1.2.1.val then -1 else 0) else 0 := by
    by_cases ht : 1 ≤ x.1.2.2.val ∧ weight x ≠ 0
    · obtain ⟨x', h1, h2, h3⟩ := exists_pred ht.1
      have hw : weight x' = weight x - 1 := by rw [weight_eq x', hwx]; omega
      rw [truncatedJordanMatrix, shiftMatrix_mul_apply_of_pred (fun z => weight z ≠ -1) _
        ⟨h1, h2, h3⟩ (show weight x' ≠ -1 by omega), weightPreservingMatrix_apply, h1, h2]
      by_cases hc : x.1.1 = y.1.1
      · simp only [hc, ht, true_and, ne_eq, not_false_eq_true]
        split_ifs <;> first | rfl | omega
      · simp [hc]
    · rw [truncatedJordanMatrix, shiftMatrix_mul_apply_eq_zero (fun z => weight z ≠ -1) _
        (fun k h1 h2 h3 => by
          have : weight k = weight x - 1 := by rw [weight_eq k, hwx]; omega
          intro hk
          have hk' : weight k ≠ -1 := hk
          exact ht ⟨by omega, by omega⟩)]
      exact Eq.symm (ite_eq_right fun h => ht ⟨h.1, h.2.1⟩)
  have e2 : (weightPreservingMatrix r q F * truncatedJordanMatrix r q F) x y =
      if y.1.2.2.val + 1 < 2 * (y.1.2.1.val + 1) ∧ weight y ≠ -1 ∧ x.1.1 = y.1.1 ∧
        weight x = weight y + 1 then
        (if weight x < 0 then (if y.1.2.1.val < x.1.2.1.val then 1 else 0)
          else if x.1.2.1.val ≤ y.1.2.1.val then -1 else 0) else 0 := by
    by_cases hs : y.1.2.2.val + 1 < 2 * (y.1.2.1.val + 1) ∧ weight y ≠ -1
    · obtain ⟨y', h1, h2, h3⟩ := exists_succ hs.1
      have hw : weight y' = weight y + 1 := by rw [weight_eq y', hwy]; omega
      rw [truncatedJordanMatrix, mul_shiftMatrix_apply_of_succ (fun z => weight z ≠ -1) _ x
        ⟨h1, h2, h3⟩ hs.2, weightPreservingMatrix_apply, h1, h2, hw]
      by_cases hc : x.1.1 = y.1.1
      · simp only [hc, hs, true_and, ne_eq, not_false_eq_true]
      · simp [hc]
    · rw [truncatedJordanMatrix, mul_shiftMatrix_apply_eq_zero (fun z => weight z ≠ -1) _ x (by
        by_cases h : weight y ≠ -1
        · exact Or.inr (by omega)
        · exact Or.inl h)]
      exact Eq.symm (ite_eq_right fun h => hs ⟨h.1, h.2.1⟩)
  rw [e1, e2]
  by_cases hc : x.1.1 = y.1.1
  · simp only [hc, true_and]
    split_ifs <;> first | rfl | omega
  · simp [hc]

theorem jordanMatrix_sub_truncated_apply (x y : JordanBasis r q) :
    (jordanMatrix r q F - truncatedJordanMatrix r q F) x y =
      if x.1.1 = y.1.1 ∧ x.1.2.1.val = y.1.2.1.val ∧ x.1.2.2.val = y.1.2.2.val + 1 ∧
        weight y = -1 then 1 else 0 := by
  rw [Matrix.sub_apply, jordanMatrix, truncatedJordanMatrix, shiftMatrix, shiftMatrix,
    Matrix.of_apply, Matrix.of_apply]
  by_cases hc : x.1.1 = y.1.1
  · simp only [hc, true_and, and_true, ne_eq]
    split_ifs <;> first | omega | simp
  · simp [hc]

theorem rank_jordanMatrix_sub_truncated :
    (jordanMatrix r q F - truncatedJordanMatrix r q F).rank = r * q := by
  refine le_antisymm ?_ ?_
  · have := rank_le_card_of_cols (jordanMatrix r q F - truncatedJordanMatrix r q F)
      (fun t : Fin r × Fin q => basisIndex t.1 t.2.val t.2.val t.2.isLt (by omega)) fun y => ?_
    · simpa using this
    by_cases hw : weight y = -1
    · have e : basisIndex y.1.1 y.1.2.1.val y.1.2.1.val y.1.2.1.isLt (by omega) = y := by
        rw [jordanBasis_ext_iff]
        refine ⟨rfl, rfl, ?_⟩
        rw [weight_eq] at hw
        simp only [basisIndex_position]
        omega
      refine Or.inl ⟨(y.1.1, y.1.2.1), fun x => ?_⟩
      dsimp only
      rw [e]
    · exact Or.inr fun x => by
        rw [jordanMatrix_sub_truncated_apply]
        exact ite_eq_right fun h => hw h.2.2.2
  · have := B0044.card_le_rank_of_cols (κ := Fin r × Fin q)
      (jordanMatrix r q F - truncatedJordanMatrix r q F)
      (fun t => basisIndex t.1 t.2.val t.2.val t.2.isLt (by omega))
      (fun t => basisIndex t.1 t.2.val (t.2.val + 1) t.2.isLt (by omega)) (fun _ => 1)
      (fun t t' h => by
        rw [jordanBasis_ext_iff] at h
        simp only [basisIndex_copy, basisIndex_block] at h
        exact Prod.ext h.1 (Fin.ext h.2.1))
      (fun _ => one_ne_zero) fun t x => by
        rw [jordanMatrix_sub_truncated_apply]
        refine if_congr ?_ rfl rfl
        rw [jordanBasis_ext_iff]
        simp only [basisIndex_copy, basisIndex_block, basisIndex_position, weight_basisIndex]
        constructor
        · rintro ⟨a, b, c, -⟩
          exact ⟨a, b, c⟩
        · rintro ⟨a, b, c⟩
          exact ⟨a, b, c, by omega⟩
    simpa using this

theorem rank_jordanMatrix_commutator (hq : 1 ≤ q) :
    (jordanMatrix r q F * weightPreservingMatrix r q F -
      weightPreservingMatrix r q F * jordanMatrix r q F).rank = r := by
  refine le_antisymm ?_ ?_
  · have := rank_le_card_of_cols
      (jordanMatrix r q F * weightPreservingMatrix r q F -
        weightPreservingMatrix r q F * jordanMatrix r q F)
      (fun c : Fin r => basisIndex c 0 0 hq (by omega)) fun y => ?_
    · simpa using this
    by_cases hw : weight y = -1
    · refine Or.inl ⟨y.1.1, fun x => ?_⟩
      rw [jordanMatrix_commutator_apply, jordanMatrix_commutator_apply]
      refine if_congr ?_ rfl rfl
      simp [hw]
    · exact Or.inr fun x => by
        rw [jordanMatrix_commutator_apply]
        exact ite_eq_right fun h => hw h.2.2
  · have := card_le_rank_of_lowerTriangular
      (jordanMatrix r q F * weightPreservingMatrix r q F -
        weightPreservingMatrix r q F * jordanMatrix r q F)
      (fun c : Fin r => basisIndex c 0 1 hq (by omega))
      (fun c : Fin r => basisIndex c 0 0 hq (by omega)) id Function.injective_id
      (fun c => by
        rw [jordanMatrix_commutator_apply, ite_eq_left]
        · exact one_ne_zero
        · simp)
      (fun c c' h => by
        rw [jordanMatrix_commutator_apply] at h
        by_cases hc : c = c'
        · exact le_of_eq hc.symm
        · rw [ite_eq_right fun h' => hc h'.1] at h
          exact absurd rfl h)
    simpa using this

theorem negOddBlockProjection_commute :
    jordanMatrix r q F * negOddBlockProjection r q F =
      negOddBlockProjection r q F * jordanMatrix r q F := by
  ext x y
  have hx := x.2
  have hy := y.2
  by_cases ht : 1 ≤ x.1.2.2.val
  · obtain ⟨x', h1, h2, h3⟩ := exists_pred ht
    rw [jordanMatrix_mul_apply_of_pred _ ⟨h1, h2, h3⟩, negOddBlockProjection_apply, h1, h2]
    by_cases hs : y.1.2.2.val + 1 < 2 * (y.1.2.1.val + 1)
    · obtain ⟨y', g1, g2, g3⟩ := exists_succ hs
      rw [mul_jordanMatrix_apply_of_succ _ x ⟨g1, g2, g3⟩, negOddBlockProjection_apply, g1, g2]
      by_cases hc : x.1.1 = y.1.1
      · simp only [hc, true_and]
        split_ifs <;> first | rfl | omega
      · simp [hc]
    · rw [mul_jordanMatrix_apply_of_last _ x (by omega)]
      exact ite_eq_right fun h => by
        obtain ⟨-, a, b, -⟩ := h
        omega
  · rw [jordanMatrix_mul_apply_of_zero _ (by omega)]
    by_cases hs : y.1.2.2.val + 1 < 2 * (y.1.2.1.val + 1)
    · obtain ⟨y', g1, g2, g3⟩ := exists_succ hs
      rw [mul_jordanMatrix_apply_of_succ _ x ⟨g1, g2, g3⟩, negOddBlockProjection_apply]
      exact (ite_eq_right fun h => by
        obtain ⟨-, -, b, -⟩ := h
        omega).symm
    · rw [mul_jordanMatrix_apply_of_last _ x (by omega)]

end B0099
