module

public import B0103.Cyclotomic.Shift
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

namespace B0103

open Polynomial Finset

variable {p : ℕ}

noncomputable def binomialQuotient (a : ℕ) : ℤ[X] :=
  ∑ i ∈ range a, ((a.choose (i + 1) : ℕ) : ℤ[X]) * X ^ i

theorem X_mul_binomialQuotient (a : ℕ) : X * binomialQuotient a = (X + 1) ^ a - 1 := by
  rw [add_pow, Finset.sum_range_succ', binomialQuotient, Finset.mul_sum]
  simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one, add_sub_cancel_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem eval_zero_binomialQuotient (a : ℕ) : eval 0 (binomialQuotient a) = a := by
  rcases a with _ | a
  · simp [binomialQuotient]
  · rw [binomialQuotient, eval_finsetSum, Finset.sum_range_succ']
    simp

noncomputable def nodePolynomial (p ℓ : ℕ) : Polynomial ℤ[X] :=
  ∏ a ∈ range (p ^ (ℓ + 1)), (X - C (binomialQuotient a))

theorem nodePolynomial_monic (ℓ : ℕ) : (nodePolynomial p ℓ).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

theorem natDegree_nodePolynomial (ℓ : ℕ) : (nodePolynomial p ℓ).natDegree = p ^ (ℓ + 1) := by
  rw [nodePolynomial, natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
  simp

noncomputable def remainderCoeff (p ℓ r m : ℕ) : ℤ[X] :=
  ((X ^ m : Polynomial ℤ[X]) %ₘ nodePolynomial p ℓ).coeff r

noncomputable def remainderMonomial (p ℓ r m : ℕ) : ℤ[X] :=
  if m < r then 0 else X ^ (m - r) * remainderCoeff p ℓ r m

noncomputable def remainderMap (p ℓ r : ℕ) : ℤ[X] →+ ℤ[X] where
  toFun B := B.sum fun m c => C c * remainderMonomial p ℓ r m
  map_zero' := Polynomial.sum_zero_index _
  map_add' B D := Polynomial.sum_add_index _ _ _ (fun _ => by simp)
    (fun _ _ _ => by rw [C_add, add_mul])

theorem remainderMap_monomial (ℓ r m : ℕ) (c : ℤ) :
    remainderMap p ℓ r (monomial m c) = C c * remainderMonomial p ℓ r m := by
  show (monomial m c).sum (fun m c => C c * remainderMonomial p ℓ r m) = _
  rw [sum_monomial_index]
  simp

theorem remainderMap_X_pow (ℓ r m : ℕ) :
    remainderMap p ℓ r (X ^ m) = remainderMonomial p ℓ r m := by
  rw [X_pow_eq_monomial, remainderMap_monomial, C_1, one_mul]

theorem remainderCoeff_of_lt (ℓ r : ℕ) {m : ℕ} (hm : m < p ^ (ℓ + 1)) :
    remainderCoeff p ℓ r m = if r = m then 1 else 0 := by
  rw [remainderCoeff, (modByMonic_eq_self_iff (nodePolynomial_monic ℓ)).2, coeff_X_pow]
  rw [degree_eq_natDegree (nodePolynomial_monic (p := p) ℓ).ne_zero, natDegree_nodePolynomial,
    degree_X_pow]
  exact_mod_cast hm

theorem X_pow_mul_remainderMap (ℓ r : ℕ) (hr : r < p ^ (ℓ + 1)) (B : ℤ[X]) :
    X ^ r * remainderMap p ℓ r B =
      ((aeval (C X * X : Polynomial ℤ[X]) B) %ₘ nodePolynomial p ℓ).coeff r := by
  induction B using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add, mul_add, hf, hg, map_add, add_modByMonic, coeff_add]
  | monomial m c =>
    rw [← smul_X_eq_monomial, map_zsmul, map_zsmul (aeval (R := ℤ) (C X * X : Polynomial ℤ[X])),
      ← modByMonicHom_apply, map_zsmul, modByMonicHom_apply, AddMonoidAlgebra.coeff_smul_apply,
      mul_smul_comm]
    congr 1
    rw [remainderMap_X_pow, map_pow, aeval_X, mul_pow, ← C_pow, ← smul_eq_C_mul, smul_modByMonic,
      AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, remainderMonomial]
    split_ifs with hmr
    · have h := remainderCoeff_of_lt (p := p) ℓ r (lt_trans hmr hr)
      rw [remainderCoeff, ite_eq_right (Nat.ne_of_gt hmr)] at h
      rw [h, mul_zero, mul_zero]
    · rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' (not_lt.1 hmr), remainderCoeff]

theorem remainderMonomial_of_lt (ℓ r : ℕ) (hr : r < p ^ (ℓ + 1)) {m : ℕ} (hm : m < p ^ (ℓ + 1)) :
    remainderMonomial p ℓ r m = if m = r then 1 else 0 := by
  rw [remainderMonomial]
  split_ifs with h1 h2 h2
  · omega
  · rfl
  · subst h2
    rw [remainderCoeff_of_lt ℓ m hm, ite_eq_left rfl, Nat.sub_self, pow_zero, one_mul]
  · rw [remainderCoeff_of_lt ℓ r hm, ite_eq_right (Ne.symm h2), mul_zero]

theorem X_pow_dvd_remainderMonomial (ℓ r m : ℕ) : X ^ (m - r) ∣ remainderMonomial p ℓ r m := by
  rw [remainderMonomial]
  split_ifs
  · exact dvd_zero _
  · exact dvd_mul_right _ _

theorem coeff_remainderMonomial (ℓ r : ℕ) {m : ℕ} (hm : r ≤ m) :
    (remainderMonomial p ℓ r m).coeff (m - r) = eval 0 (remainderCoeff p ℓ r m) := by
  have h := coeff_X_pow_mul (remainderCoeff p ℓ r m) (m - r) 0
  rw [zero_add] at h
  rw [remainderMonomial, ite_eq_right (not_lt.2 hm), h, coeff_zero_eq_eval_zero]

theorem eval_zero_remainderMonomial (ℓ r : ℕ) (hr : r < p ^ (ℓ + 1)) (m : ℕ) :
    eval 0 (remainderMonomial p ℓ r m) = if m = r then 1 else 0 := by
  rw [remainderMonomial]
  split_ifs with h1 h2 h2
  · omega
  · simp
  · subst h2
    rw [Nat.sub_self, pow_zero, one_mul, remainderCoeff_of_lt ℓ m hr, ite_eq_left rfl, eval_one]
  · have : 0 < m - r := by omega
    rw [eval_mul, eval_pow, eval_X, zero_pow this.ne', zero_mul]

end B0103
