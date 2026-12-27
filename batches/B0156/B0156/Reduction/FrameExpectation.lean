module

public import B0156.Comparison.ExchangeEnergy
public import B0156.Reduction.EntangledDecomposition
public import B0156.Reduction.SiteOperator

@[expose] public section

namespace B0156

open Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker

variable {n : ℕ}

lemma expectation_conj (G X : Operator n) (ψ : Config n → ℂ) :
    expectation (G * X * star G) ψ = expectation X (star G *ᵥ ψ) := by
  unfold expectation
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, star_mulVec, star_eq_conjTranspose,
    conjTranspose_conjTranspose]

lemma expectation_localTerm_conj (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (hA : ∀ k, A k * star (A k) = 1) (N : TwoQubitMatrix) {i j : Fin n} (hij : i ≠ j)
    (ψ : Config n → ℂ) :
    expectation (localTerm ((A i ⊗ₖ A j) * N * star (A i ⊗ₖ A j)) i j) ψ =
      expectation (localTerm N i j) (star (siteProduct A (univ : Finset (Fin n)).toList) *ᵥ ψ) := by
  rw [← expectation_conj, siteProduct_conj_localTerm A hA N hij _ (nodup_toList _)]
  simp only [siteFactor, mem_toList, mem_univ, ite_true]

noncomputable def frameOperator (L : Finset (Fin n)) (V W : Matrix (Fin 2) (Fin 2) ℂ) :
    Operator n :=
  siteProduct (fun k => if k ∈ L then V else W) (univ : Finset (Fin n)).toList

lemma expectation_localTerm_frame {V W : Matrix (Fin 2) (Fin 2) ℂ} (hV : V * star V = 1)
    (hW : W * star W = 1) {σ α β : ℝ} {a : Fin 2 × Fin 2 → ℂ}
    (ha : (V ⊗ₖ W) *ᵥ ((σ : ℂ) • biasedVector α β) = a) (L : Finset (Fin n)) {i j : Fin n}
    (hi : i ∈ L) (hj : j ∉ L) (ψ : Config n → ℂ) :
    expectation (localTerm (vecMulVec a (star a)) i j) ψ =
      σ ^ 2 * exchangeEnergy (fun k => if k ∈ L then α else β)
        (star (frameOperator L V W) *ᵥ ψ) i j := by
  have hij : i ≠ j := fun h => hj (h ▸ hi)
  have hA : ∀ k, (fun k => if k ∈ L then V else W) k *
      star ((fun k => if k ∈ L then V else W) k) = 1 := fun k => by
    by_cases hk : k ∈ L
    · simp only [hk, ite_true, hV]
    · simp only [hk, ite_false, hW]
  have hVW : V ⊗ₖ W = (fun k => if k ∈ L then V else W) i ⊗ₖ
      (fun k => if k ∈ L then V else W) j := by
    simp only [hi, hj, ite_true, ite_false]
  rw [← ha, vecMulVec_mulVec_star, hVW, expectation_localTerm_conj _ hA _ hij,
    vecMulVec_real_smul, localTerm_smul, expectation_smul]
  have hy : biasedVector α β = exchangeVector (fun k => if k ∈ L then α else β) i j := by
    rw [exchangeVector_eq_biasedVector]
    simp only [hi, hj, ite_true, ite_false]
  rw [hy, expectation_localTerm_exchange _ hij]
  unfold frameOperator
  ring

def symmetrization (H : Finset (Fin n × Fin n)) (w : Fin n × Fin n → ℝ) :
    Fin n → Fin n → ℝ := fun i j =>
  (if (i, j) ∈ H then w (i, j) else 0) + (if (j, i) ∈ H then w (j, i) else 0)

lemma isWeight_symmetrization {H : Finset (Fin n × Fin n)} (hH : DistinctPairs H)
    {w : Fin n × Fin n → ℝ} (hw : ∀ T, 0 ≤ w T) : IsWeight (symmetrization H w) := by
  refine ⟨fun i j => ?_, fun i j => ?_, fun i => ?_⟩
  · unfold symmetrization
    ring
  · unfold symmetrization
    have h1 : 0 ≤ (if (i, j) ∈ H then w (i, j) else 0) := by split_ifs <;> simp [hw]
    have h2 : 0 ≤ (if (j, i) ∈ H then w (j, i) else 0) := by split_ifs <;> simp [hw]
    linarith
  · unfold symmetrization
    have h : (i, i) ∉ H := fun h => hH _ h rfl
    simp [h]

lemma sum_symmetrization_mul {H : Finset (Fin n × Fin n)} (w : Fin n × Fin n → ℝ)
    {f : Fin n → Fin n → ℝ} (hf : ∀ i j, f i j = f j i) :
    ∑ i, ∑ j, symmetrization H w i j * f i j = 2 * ∑ T ∈ H, w T * f T.1 T.2 := by
  have e1 : ∑ i, ∑ j, symmetrization H w i j * f i j =
      ∑ p : Fin n × Fin n, ((if p ∈ H then w p * f p.1 p.2 else 0) +
        (if p.swap ∈ H then w p.swap * f p.1 p.2 else 0)) := by
    rw [← Fintype.sum_prod_type']
    refine sum_congr rfl fun p _ => ?_
    unfold symmetrization
    simp only [Prod.mk.eta, add_mul, ite_mul, zero_mul]
    rfl
  have e2 : ∑ p : Fin n × Fin n, (if p.swap ∈ H then w p.swap * f p.1 p.2 else 0) =
      ∑ p : Fin n × Fin n, (if p ∈ H then w p * f p.1 p.2 else 0) :=
    Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun p => by
      rw [hf p.1 p.2]
      rfl
  rw [e1, sum_add_distrib, e2, ← two_mul, sum_ite_mem, univ_inter]

lemma expectation_exchangeOperator_symmetrization {H : Finset (Fin n × Fin n)}
    (hH : DistinctPairs H) {w : Fin n × Fin n → ℝ} (hw : ∀ T, 0 ≤ w T) (s : Fin n → ℝ)
    (ψ : Config n → ℂ) :
    expectation (exchangeOperator s (symmetrization H w)) ψ =
      ∑ T ∈ H, w T * exchangeEnergy s ψ T.1 T.2 := by
  rw [expectation_exchangeOperator s _ (isWeight_symmetrization hH hw),
    sum_symmetrization_mul w (fun i j => exchangeEnergy_comm s ψ i j)]
  ring

end B0156
