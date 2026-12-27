module

public import B0166.Cone.Count

@[expose] public section

noncomputable section

namespace B0166

open MvPolynomial Finset Module

variable {F : Type*} [Field F] {N : ℕ} (Z : Set (Fin N → F)) {r : ℕ}
  (f : Fin r → MvPolynomial (Fin N) F) (deg : Fin r → ℕ) (M : ℕ)

def monomialProduct (α : Fin N → ℕ) (β : Fin r → ℕ) : MvPolynomial (Fin N) F :=
  (∏ i, X i ^ α i) * ∏ j, f j ^ β j

def productWeight (α : Fin N → ℕ) (β : Fin r → ℕ) : ℕ := ∑ i, α i + ∑ j, β j * deg j

def spanStep (t : ℕ) : Submodule F (Z → F) :=
  Submodule.span F {φ | ∃ α β, (∀ i, α i < M) ∧ productWeight deg α β ≤ t ∧
    φ = restrictPoly Z (monomialProduct f α β)}

variable {Z f deg M}

theorem spanStep_mono {t t' : ℕ} (h : t ≤ t') : spanStep Z f deg M t ≤ spanStep Z f deg M t' :=
  Submodule.span_mono fun _ ⟨α, β, h1, h2, h3⟩ => ⟨α, β, h1, h2.trans h, h3⟩

theorem monomialProduct_mul (α : Fin N → ℕ) (β : Fin r → ℕ) (j : Fin r) :
    monomialProduct f α β * f j = monomialProduct f α (β + Pi.single j 1) := by
  classical
  simp only [monomialProduct, Pi.add_apply, pow_add, prod_mul_distrib, mul_assoc]
  congr 2
  rw [Fintype.prod_eq_single j]
  · simp
  · intro j' hj'
    simp [hj']

theorem productWeight_add_single (α : Fin N → ℕ) (β : Fin r → ℕ) (j : Fin r) :
    productWeight deg α (β + Pi.single j 1) = productWeight deg α β + deg j := by
  classical
  simp only [productWeight, Pi.add_apply, add_mul, sum_add_distrib, add_assoc]
  congr 2
  rw [Fintype.sum_eq_single j]
  · simp
  · intro j' hj'
    simp [hj']

theorem spanStep_mul {t : ℕ} (j : Fin r) {φ : Z → F} (hφ : φ ∈ spanStep Z f deg M t) :
    φ * restrictPoly Z (f j) ∈ spanStep Z f deg M (t + deg j) := by
  induction hφ using Submodule.span_induction with
  | mem φ hφ =>
    obtain ⟨α, β, h1, h2, rfl⟩ := hφ
    refine Submodule.subset_span ⟨α, β + Pi.single j 1, h1, ?_, ?_⟩
    · rw [productWeight_add_single]
      omega
    · rw [← restrictPoly_mul, monomialProduct_mul]
  | zero => simp
  | add φ ψ _ _ hφ hψ => rw [add_mul]; exact Submodule.add_mem _ hφ hψ
  | smul c φ _ hφ => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hφ

theorem prod_X_pow_eq_monomial (s : Fin N →₀ ℕ) :
    (∏ i, X i ^ s i : MvPolynomial (Fin N) F) = monomial s 1 := by
  rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype]
  intro i
  rw [pow_zero]

theorem totalDegree_prod_le {ι : Type*} (s : Finset ι) (g : ι → MvPolynomial (Fin N) F) :
    (∏ i ∈ s, g i).totalDegree ≤ ∑ i ∈ s, (g i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

theorem totalDegree_prod_X_pow (α : Fin N → ℕ) :
    (∏ i, X i ^ α i : MvPolynomial (Fin N) F).totalDegree ≤ ∑ i, α i := by
  refine (totalDegree_prod_le _ _).trans (sum_le_sum fun i _ => ?_)
  exact (totalDegree_pow _ _).trans (by rw [totalDegree_X, mul_one])

theorem restrict_mem_spanStep (hdeg : ∀ j, 1 ≤ deg j) (_hM : 1 ≤ M) (hdegM : ∀ j, deg j ≤ M)
    (hdec : ∀ i : Fin N, ∃ g : Fin r → MvPolynomial (Fin N) F,
      (∀ j, (g j).totalDegree ≤ M - deg j) ∧
        restrictPoly Z (X i ^ M) = restrictPoly Z (∑ j, g j * f j)) :
    ∀ t (p : MvPolynomial (Fin N) F), p.totalDegree ≤ t →
      restrictPoly Z p ∈ spanStep Z f deg M t := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro p hp
  rw [p.as_sum, map_sum]
  refine Submodule.sum_mem _ fun s hs => ?_
  have hst : s.sum (fun _ e => e) ≤ t := (le_totalDegree hs).trans hp
  rw [show monomial s (p.coeff s) = p.coeff s • monomial s 1 by
    rw [smul_monomial, smul_eq_mul, mul_one], map_smul]
  refine Submodule.smul_mem _ _ ?_
  have hsum : ∑ i, s i = s.sum (fun _ e => e) :=
    (Finsupp.sum_fintype s (fun _ e => e) (fun _ => rfl)).symm
  by_cases hsmall : ∀ i, s i < M
  · refine Submodule.subset_span ⟨fun i => s i, 0, hsmall, ?_, ?_⟩
    · simp only [productWeight, Pi.zero_apply, zero_mul, sum_const_zero, add_zero]
      omega
    · rw [monomialProduct]
      simp [prod_X_pow_eq_monomial]
  · push Not at hsmall
    obtain ⟨i, hi⟩ := hsmall
    obtain ⟨g, hg, hgeq⟩ := hdec i
    let s' : Fin N → ℕ := Function.update (fun k => s k) i (s i - M)
    have hsplit : (monomial s 1 : MvPolynomial (Fin N) F) = X i ^ M * ∏ k, X k ^ s' k := by
      rw [← prod_X_pow_eq_monomial]
      rw [← Finset.mul_prod_erase univ _ (mem_univ i), ← Finset.mul_prod_erase univ _ (mem_univ i)]
      simp only [s', Function.update_self]
      rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hi]
      congr 1
      refine prod_congr rfl fun k hk => ?_
      rw [Function.update_of_ne (ne_of_mem_erase hk)]
    have hs'sum : ∑ k, s' k = ∑ k, s k - M := by
      have h1 := Finset.add_sum_erase univ (fun k => s k) (mem_univ i)
      have h2 := Finset.add_sum_erase univ s' (mem_univ i)
      have h3 : ∑ k ∈ univ.erase i, s' k = ∑ k ∈ univ.erase i, s k :=
        sum_congr rfl fun k hk => by simp only [s', Function.update_of_ne (ne_of_mem_erase hk)]
      have h4 : s' i = s i - M := by simp [s']
      beta_reduce at h1 h2
      omega
    rw [hsplit, restrictPoly_mul, hgeq, ← restrictPoly_mul, sum_mul, map_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    have hdj : deg j ≤ t := (hdegM j).trans (hi.trans (by
      have := single_le_sum (f := fun k => s k) (fun _ _ => Nat.zero_le _) (mem_univ i)
      omega))
    have hq : (g j * ∏ k, X k ^ s' k).totalDegree ≤ t - deg j := by
      refine (totalDegree_mul _ _).trans ?_
      have := hg j
      have := hdegM j
      have := totalDegree_prod_X_pow (F := F) s'
      have := single_le_sum (f := fun k => s k) (fun _ _ => Nat.zero_le _) (mem_univ i)
      beta_reduce at this
      omega
    have hmem := ih (t - deg j) (by have := hdeg j; omega) _ hq
    rw [show g j * f j * ∏ k, X k ^ s' k = (g j * ∏ k, X k ^ s' k) * f j by ring,
      restrictPoly_mul]
    have := spanStep_mul j hmem
    rwa [Nat.sub_add_cancel hdj] at this

end B0166
