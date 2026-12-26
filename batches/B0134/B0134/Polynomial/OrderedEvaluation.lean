module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import B0134.Linear.Rank
public import B0134.Statements.Main

@[expose] public section

namespace B0134

open Module B0038 MvPolynomial

universe u

noncomputable section

variable {K : Type u} [Field K] {s : ℕ}

section Ring

variable {R : Type*} [Ring R] [Algebra K R]

def orderedMonomial (T : Fin s → R) (a : Fin s →₀ ℕ) : R :=
  (List.ofFn fun j => T j ^ a j).prod

def orderedEval (T : Fin s → R) (f : MvPolynomial (Fin s) K) : R :=
  ∑ a ∈ f.support, f.coeff a • orderedMonomial T a

theorem orderedEval_eq_sum (T : Fin s → R) (f : MvPolynomial (Fin s) K)
    {S : Finset (Fin s →₀ ℕ)} (h : f.support ⊆ S) :
    orderedEval T f = ∑ a ∈ S, f.coeff a • orderedMonomial T a := by
  refine Finset.sum_subset h fun a _ ha => ?_
  rw [MvPolynomial.mem_support_iff, not_not] at ha
  rw [ha, zero_smul]

theorem orderedEval_add (T : Fin s → R) (f g : MvPolynomial (Fin s) K) :
    orderedEval T (f + g) = orderedEval T f + orderedEval T g := by
  classical
  rw [orderedEval_eq_sum T (f + g) (MvPolynomial.support_add (p := f) (q := g)),
    orderedEval_eq_sum T f Finset.subset_union_left,
    orderedEval_eq_sum T g Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show (f + g).coeff a = f.coeff a + g.coeff a by simp, add_smul]

theorem orderedEval_smul (T : Fin s → R) (c : K) (f : MvPolynomial (Fin s) K) :
    orderedEval T (c • f) = c • orderedEval T f := by
  rw [orderedEval_eq_sum T (c • f) (MvPolynomial.support_smul (a := c) (f := f)), orderedEval,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_smul]

def orderedEvalLinearMap (T : Fin s → R) : MvPolynomial (Fin s) K →ₗ[K] R where
  toFun := orderedEval T
  map_add' := orderedEval_add T
  map_smul' := orderedEval_smul T

theorem orderedEvalLinearMap_apply (T : Fin s → R) (f : MvPolynomial (Fin s) K) :
    orderedEvalLinearMap T f = orderedEval T f := rfl

theorem orderedEval_sub (T : Fin s → R) (f g : MvPolynomial (Fin s) K) :
    orderedEval T (f - g) = orderedEval T f - orderedEval T g :=
  map_sub (orderedEvalLinearMap T) f g

theorem orderedEval_sum {ι : Type*} (T : Fin s → R) (S : Finset ι)
    (f : ι → MvPolynomial (Fin s) K) :
    orderedEval T (∑ i ∈ S, f i) = ∑ i ∈ S, orderedEval T (f i) :=
  map_sum (orderedEvalLinearMap T) f S

theorem orderedEval_monomial (T : Fin s → R) (a : Fin s →₀ ℕ) (c : K) :
    orderedEval T (monomial a c) = c • orderedMonomial T a := by
  classical
  rw [orderedEval_eq_sum T (monomial a c) (MvPolynomial.support_monomial_subset),
    Finset.sum_singleton]
  simp

theorem orderedMonomial_zero (T : Fin s → R) : orderedMonomial T 0 = 1 := by
  simp [orderedMonomial]

theorem orderedEval_one (T : Fin s → R) : orderedEval T (1 : MvPolynomial (Fin s) K) = 1 := by
  rw [← MvPolynomial.C_1, MvPolynomial.C_apply, orderedEval_monomial, orderedMonomial_zero,
    one_smul]

theorem map_orderedMonomial {R' : Type*} [Ring R'] [Algebra K R'] (φ : R →ₐ[K] R')
    (T : Fin s → R) (a : Fin s →₀ ℕ) :
    φ (orderedMonomial T a) = orderedMonomial (fun j => φ (T j)) a := by
  simp [orderedMonomial, map_list_prod, List.map_ofFn, Function.comp_def]

theorem map_orderedEval {R' : Type*} [Ring R'] [Algebra K R'] (φ : R →ₐ[K] R')
    (T : Fin s → R) (f : MvPolynomial (Fin s) K) :
    φ (orderedEval T f) = orderedEval (fun j => φ (T j)) f := by
  simp only [orderedEval, map_sum, map_smul, map_orderedMonomial]

theorem orderedEval_matrix_eq {n : ℕ} (T : Fin s → Matrix (Fin n) (Fin n) K)
    (f : MvPolynomial (Fin s) K) : Statements.orderedEval T f = orderedEval T f := rfl

end Ring

section CommRing

variable {A : Type*} [CommRing A] [Algebra K A]

theorem orderedMonomial_eq_aeval (x : Fin s → A) (a : Fin s →₀ ℕ) :
    orderedMonomial x a = aeval x (monomial a (1 : K)) := by
  rw [MvPolynomial.aeval_monomial, map_one, one_mul,
    Finsupp.prod_fintype _ _ (fun i => pow_zero (x i)), orderedMonomial, List.prod_ofFn]

theorem orderedEval_eq_aeval (x : Fin s → A) (f : MvPolynomial (Fin s) K) :
    orderedEval x f = aeval x f := by
  conv_rhs => rw [MvPolynomial.as_sum f]
  rw [map_sum, orderedEval]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [orderedMonomial_eq_aeval (K := K), ← map_smul, MvPolynomial.smul_monomial, smul_eq_mul,
    mul_one]

end CommRing

section End

variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem rk_comm_orderedMonomial_le (X : Module.End K V) (T : Fin s → Module.End K V)
    (a : Fin s →₀ ℕ) : rk (comm X (orderedMonomial T a)) ≤ ∑ j, a j * rk (comm X (T j)) := by
  refine (rk_comm_list_prod_le X _).trans ?_
  rw [List.map_ofFn, List.sum_ofFn]
  exact Finset.sum_le_sum fun j _ => rk_comm_pow_le X (T j) (a j)

theorem rk_mul_prod_ofFn_sub_le : ∀ {s : ℕ} (T : Fin s → Module.End K V) (b : Fin s → ℕ)
    (j : Fin s), rk (T j * (List.ofFn fun i => T i ^ b i).prod -
      (List.ofFn fun i => T i ^ Function.update b j (b j + 1) i).prod) ≤
      ∑ i, b i * rk (comm (T j) (T i))
  | 0, _, _, j => j.elim0
  | s + 1, T, b, j => by
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, Fin.sum_univ_succ]
    induction j using Fin.cases with
    | zero =>
      have h₁ : Function.update b 0 (b 0 + 1) 0 = b 0 + 1 := Function.update_self _ _ _
      have h₂ : ∀ i : Fin s, Function.update b 0 (b 0 + 1) i.succ = b i.succ :=
        fun i => Function.update_of_ne (Fin.succ_ne_zero i) _ _
      simp only [h₁, h₂, pow_succ', mul_assoc, sub_self, rk_zero]
      exact Nat.zero_le _
    | succ j =>
      have h₁ : Function.update b j.succ (b j.succ + 1) 0 = b 0 :=
        Function.update_of_ne (Fin.succ_ne_zero j).symm _ _
      have h₂ : ∀ i : Fin s, Function.update b j.succ (b j.succ + 1) i.succ =
          Function.update (fun i => b i.succ) j (b j.succ + 1) i := by
        intro i
        by_cases hi : i = j
        · subst hi
          simp
        · rw [Function.update_of_ne hi,
            Function.update_of_ne (fun h => hi (Fin.succ_injective _ h))]
      simp only [h₁, h₂]
      set P := (List.ofFn fun i : Fin s => T i.succ ^ b i.succ).prod
      set P' := (List.ofFn fun i : Fin s =>
        T i.succ ^ Function.update (fun i => b i.succ) j (b j.succ + 1) i).prod
      have ih : rk (T j.succ * P - P') ≤ ∑ i : Fin s, b i.succ * rk (comm (T j.succ) (T i.succ)) :=
        rk_mul_prod_ofFn_sub_le (fun i => T i.succ) (fun i => b i.succ) j
      have e : T j.succ * (T 0 ^ b 0 * P) - T 0 ^ b 0 * P' =
          comm (T j.succ) (T 0 ^ b 0) * P + T 0 ^ b 0 * (T j.succ * P - P') := by
        simp only [B0038.comm]
        noncomm_ring
      rw [e]
      have h₃ := rk_add_le (comm (T j.succ) (T 0 ^ b 0) * P) (T 0 ^ b 0 * (T j.succ * P - P'))
      have h₄ := rk_mul_le_left (comm (T j.succ) (T 0 ^ b 0)) P
      have h₅ := rk_mul_le_right (T 0 ^ b 0) (T j.succ * P - P')
      have h₆ := rk_comm_pow_le (T j.succ) (T 0) (b 0)
      omega

theorem rk_mul_orderedMonomial_sub_le (T : Fin s → Module.End K V) (a : Fin s →₀ ℕ)
    (j : Fin s) : rk (T j * orderedMonomial T a - orderedMonomial T (a + Finsupp.single j 1)) ≤
      ∑ i, a i * rk (comm (T j) (T i)) := by
  have e : ⇑(a + Finsupp.single j 1 : Fin s →₀ ℕ) = Function.update (⇑a) j (a j + 1) := by
    funext i
    rw [Finsupp.add_apply, Finsupp.single_apply, Function.update_apply]
    by_cases hi : i = j
    · subst hi
      simp
    · rw [ite_eq_right (Ne.symm hi), ite_eq_right hi, add_zero]
  unfold orderedMonomial
  rw [e]
  exact rk_mul_prod_ofFn_sub_le T a j

end End

end

end B0134
