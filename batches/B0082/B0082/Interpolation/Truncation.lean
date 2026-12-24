module

public import B0082.Interpolation.Bounded
public import B0082.Code.ReedSolomon
public import Mathlib.Algebra.MvPolynomial.Degrees

@[expose] public section

namespace B0082

open MvPolynomial

variable {F : Type*} [Field F]

noncomputable def truncation (P : ℕ) (a : MvPolynomial (Fin 2) F) : MvPolynomial (Fin 2) F :=
  ∑ μ ∈ a.support.filter (fun μ => μ 0 < P ∧ μ 1 < P), monomial μ (a.coeff μ)

theorem coeff_truncation (P : ℕ) (a : MvPolynomial (Fin 2) F) (ν : Fin 2 →₀ ℕ) :
    (truncation P a).coeff ν = if ν 0 < P ∧ ν 1 < P then a.coeff ν else 0 := by
  classical
  simp only [truncation, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  by_cases hν : ν 0 < P ∧ ν 1 < P
  · by_cases hs : ν ∈ a.support
    · simp [hν, hs]
    · simp [hν, Finset.mem_filter, hs, notMem_support_iff.1 hs]
  · simp [hν, Finset.mem_filter]

theorem truncation_add (P : ℕ) (a b : MvPolynomial (Fin 2) F) :
    truncation P (a + b) = truncation P a + truncation P b := by
  ext ν
  simp only [coeff_truncation]
  split_ifs <;> simp [coeff_truncation, *]

theorem truncation_sub (P : ℕ) (a b : MvPolynomial (Fin 2) F) :
    truncation P (a - b) = truncation P a - truncation P b := by
  ext ν
  simp only [coeff_truncation]
  split_ifs <;> simp [coeff_truncation, *]

theorem truncation_C_mul (P : ℕ) (c : F) (a : MvPolynomial (Fin 2) F) :
    truncation P (C c * a) = C c * truncation P a := by
  ext ν
  simp only [coeff_truncation, MvPolynomial.coeff_C_mul]
  split_ifs <;> simp

theorem truncation_sum {ι : Type*} (P : ℕ) (s : Finset ι) (f : ι → MvPolynomial (Fin 2) F) :
    truncation P (∑ k ∈ s, f k) = ∑ k ∈ s, truncation P (f k) := by
  ext ν
  simp only [coeff_truncation, MvPolynomial.coeff_sum]
  split_ifs <;> simp

theorem le_of_mem_support_X_pow_mul {k : Fin 2} {P : ℕ} {b : MvPolynomial (Fin 2) F}
    {ν : Fin 2 →₀ ℕ} (hν : ν ∈ (X k ^ P * b).support) : P ≤ ν k := by
  classical
  obtain ⟨x, hx, y, _, rfl⟩ := Finset.mem_add.1 (support_mul _ _ hν)
  rw [X_pow_eq_monomial] at hx
  have := support_monomial_subset hx
  rw [Finset.mem_singleton] at this
  subst this
  simp

theorem truncation_X_pow_mul (k : Fin 2) (P : ℕ) (b : MvPolynomial (Fin 2) F) :
    truncation P (X k ^ P * b) = 0 := by
  ext ν
  rw [coeff_truncation, show (0 : MvPolynomial (Fin 2) F).coeff ν = 0 by simp]
  split_ifs with hν
  · by_contra h
    have := le_of_mem_support_X_pow_mul (mem_support_iff.2 h)
    fin_cases k
    · exact absurd hν.1 (by simp at this ⊢; omega)
    · exact absurd hν.2 (by simp at this ⊢; omega)
  · rfl

theorem truncation_eq_of_sub_mem {P : ℕ} {a b : MvPolynomial (Fin 2) F}
    (h : a - b ∈ Ideal.span {X 0 ^ P, X 1 ^ P}) : truncation P a = truncation P b := by
  obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.1 h
  rw [← sub_eq_zero, ← truncation_sub, ← huv, truncation_add, mul_comm u, mul_comm v,
    truncation_X_pow_mul, truncation_X_pow_mul, add_zero]

theorem truncation_eq_self {P : ℕ} {a : MvPolynomial (Fin 2) F}
    (h : ∀ ν ∈ a.support, ν 0 < P ∧ ν 1 < P) : truncation P a = a := by
  ext ν
  rw [coeff_truncation]
  split_ifs with hν
  · rfl
  · by_contra hne
    exact hν (h ν (mem_support_iff.2 (Ne.symm hne)))

theorem exists_add_pow_eq {R : Type*} [CommRing R] (a b : R) (l : ℕ) :
    ∃ r, (a + b) ^ l = b ^ l + a * r := by
  induction l with
  | zero => exact ⟨0, by simp⟩
  | succ l ih =>
    obtain ⟨r, hr⟩ := ih
    exact ⟨b ^ l + r * (a + b), by rw [pow_succ, hr, pow_succ]; ring⟩

noncomputable def shift (i : Fin 2) (t : F) :
    MvPolynomial (Fin 2) F →ₐ[F] MvPolynomial (Fin 2) F :=
  aeval fun k => if k = i then X k + C t else X k

theorem shift_X_self (i : Fin 2) (t : F) : shift i t (X i) = X i + C t := by
  simp [shift]

theorem shift_X_ne {i j : Fin 2} (h : j ≠ i) (t : F) : shift i t (X j) = X j := by
  simp [shift, h]

theorem shift_C (i : Fin 2) (t c : F) : shift i t (C c) = C c := by
  simp [shift]

def evalPoint (i : Fin 2) (u v : F) : Fin 2 → F :=
  fun k => if k = i then u else v

theorem monomial_one_eq {i j : Fin 2} (hij : i ≠ j) (μ : Fin 2 →₀ ℕ) :
    monomial μ (1 : F) = X i ^ μ i * X j ^ μ j := by
  rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_two]
  fin_cases i <;> fin_cases j <;> simp_all [mul_comm]

theorem degreeOf_shift_le {i j : Fin 2} (hij : i ≠ j) (t c : F) (r b : ℕ) :
    degreeOf i (C c * (X i + C t) ^ r * X j ^ b : MvPolynomial (Fin 2) F) ≤ r ∧
    degreeOf j (C c * (X i + C t) ^ r * X j ^ b : MvPolynomial (Fin 2) F) ≤ b := by
  classical
  have hX : ∀ k l : Fin 2, degreeOf k (X l : MvPolynomial (Fin 2) F) ≤ if k = l then 1 else 0 :=
    fun k l => by
      by_cases hkl : k = l
      · subst hkl
        simp
      · rw [degreeOf_X]
  have hlin : ∀ k : Fin 2, degreeOf k ((X i + C t) : MvPolynomial (Fin 2) F) ≤
      if k = i then 1 else 0 := fun k =>
    (degreeOf_add_le _ _ _).trans (max_le (hX k i) (by rw [degreeOf_C]; exact Nat.zero_le _))
  constructor
  · refine (degreeOf_mul_le _ _ _).trans ?_
    refine (add_le_add ((degreeOf_mul_le _ _ _).trans (add_le_add (degreeOf_C _ _).le
      (degreeOf_pow_le _ _ _))) (degreeOf_pow_le _ _ _)).trans ?_
    have h1 : degreeOf i (X i + C t : MvPolynomial (Fin 2) F) ≤ 1 := by simpa using hlin i
    have h2 : degreeOf i (X j : MvPolynomial (Fin 2) F) ≤ 0 := by simpa [hij] using hX i j
    have e1 := Nat.mul_le_mul_left r h1
    have e2 := Nat.mul_le_mul_left b h2
    simp only [mul_one, mul_zero] at e1 e2
    omega
  · refine (degreeOf_mul_le _ _ _).trans ?_
    refine (add_le_add ((degreeOf_mul_le _ _ _).trans (add_le_add (degreeOf_C _ _).le
      (degreeOf_pow_le _ _ _))) (degreeOf_pow_le _ _ _)).trans ?_
    have h1 : degreeOf j (X i + C t : MvPolynomial (Fin 2) F) ≤ 0 := by
      simpa [Ne.symm hij] using hlin j
    have h2 : degreeOf j (X j : MvPolynomial (Fin 2) F) ≤ 1 := by simp
    have e1 := Nat.mul_le_mul_left r h1
    have e2 := Nat.mul_le_mul_left b h2
    simp only [mul_one, mul_zero] at e1 e2
    omega

theorem eval_truncation_shift_monomial {i j : Fin 2} (hij : i ≠ j) {P : ℕ} (hP0 : 0 < P)
    (hP : ∀ t : F, t ^ P = t)
    (hPfrob : ∀ x y : MvPolynomial (Fin 2) F, (x + y) ^ P = x ^ P + y ^ P) (t b : F)
    (μ : Fin 2 →₀ ℕ) :
    eval (evalPoint i (-t) (-b)) (truncation P (shift i t (monomial μ 1))) =
      if μ j < P ∧ P ∣ μ i then t ^ (μ i / P) * (-b) ^ μ j else 0 := by
  rw [monomial_one_eq hij μ, map_mul, map_pow, map_pow, shift_X_self, shift_X_ne (Ne.symm hij)]
  set r := μ i % P
  set l := μ i / P
  have hμ : μ i = P * l + r := (Nat.div_add_mod _ _).symm
  have hfrobP : (X i + C t : MvPolynomial (Fin 2) F) ^ P = X i ^ P + C t := by
    rw [hPfrob, ← C_pow, hP]
  obtain ⟨R, hR⟩ := exists_add_pow_eq (X i ^ P : MvPolynomial (Fin 2) F) (C t) l
  have hsplit : (X i + C t : MvPolynomial (Fin 2) F) ^ μ i * X j ^ μ j =
      C (t ^ l) * (X i + C t) ^ r * X j ^ μ j + X i ^ P * (R * (X i + C t) ^ r * X j ^ μ j) := by
    rw [hμ, pow_add, pow_mul, hfrobP, hR, C_pow]
    ring
  rw [hsplit, truncation_add, truncation_X_pow_mul, add_zero]
  by_cases hb : μ j < P
  · rw [truncation_eq_self]
    · have hr : r < P := Nat.mod_lt _ hP0
      have hEi : evalPoint i (-t) (-b) i = -t := by simp [evalPoint]
      have hEj : evalPoint i (-t) (-b) j = -b := by simp [evalPoint, Ne.symm hij]
      simp only [map_mul, map_pow, map_add, eval_C, eval_X, hEi, hEj, neg_add_cancel]
      by_cases hdiv : P ∣ μ i
      · have : r = 0 := Nat.mod_eq_zero_of_dvd hdiv
        rw [this, ite_eq_left ⟨hb, hdiv⟩]
        simp
      · have : r ≠ 0 := fun h => hdiv (Nat.dvd_of_mod_eq_zero h)
        rw [ite_eq_right (fun h => hdiv h.2), zero_pow this]
        simp
    · intro ν hν
      have hdeg := degreeOf_shift_le hij t (t ^ l) r (μ j)
      have h1 := degreeOf_le_iff.1 hdeg.1 ν hν
      have h2 := degreeOf_le_iff.1 hdeg.2 ν hν
      have hr : r < P := Nat.mod_lt _ hP0
      fin_cases i <;> fin_cases j <;> simp_all <;> omega
  · rw [ite_eq_right (fun h => hb h.1)]
    obtain ⟨e, he⟩ : ∃ e, μ j = P + e := ⟨μ j - P, by omega⟩
    rw [he, pow_add, show C (t ^ l) * (X i + C t) ^ r * (X j ^ P * X j ^ e) =
      X j ^ P * (C (t ^ l) * (X i + C t) ^ r * X j ^ e) by ring, truncation_X_pow_mul, map_zero]

theorem truncation_shift_mem_reedSolomonCode {i j : Fin 2} (hij : i ≠ j) {d P : ℕ} {E : ℤ}
    (hP0 : 0 < P) (hEP : E < P) (hP : ∀ t : F, t ^ P = t)
    (hPfrob : ∀ x y : MvPolynomial (Fin 2) F, (x + y) ^ P = x ^ P + y ^ P) (b : F)
    {Φ : MvPolynomial (Fin 2) F} (hΦ : IsBounded d i j E Φ) :
    (fun t => eval (evalPoint i (-t) (-b)) (truncation P (shift i t Φ))) ∈
      reedSolomonCode F d := by
  classical
  refine ⟨∑ μ ∈ Φ.support, if μ j < P ∧ P ∣ μ i then
      Polynomial.C (Φ.coeff μ * (-b) ^ μ j) * Polynomial.X ^ (μ i / P) else 0,
    ?_, fun t => ?_⟩
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun μ hμ => ?_
    split_ifs with hc
    · refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
      have h1 := hΦ μ hμ
      have h2 : (μ i : ℤ) < (d + 1) * P := by
        have : (μ j : ℤ) ≤ P - 1 := by have := hc.1; omega
        nlinarith
      have h3 : μ i < (d + 1) * P := by exact_mod_cast h2
      exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hP0).2 h3)
    · simp
  · conv_lhs => rw [as_sum Φ]
    have hmono : ∀ μ, monomial μ (Φ.coeff μ) =
        C (Φ.coeff μ) * monomial μ (1 : F) := fun μ => by
      rw [C_mul_monomial, mul_one]
    simp_rw [hmono, map_sum, map_mul, shift_C, truncation_sum, truncation_C_mul, map_sum,
      map_mul, eval_C, eval_truncation_shift_monomial hij hP0 hP hPfrob t b]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    split_ifs <;> simp
    ring

end B0082
