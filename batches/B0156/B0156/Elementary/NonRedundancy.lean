module

public import B0156.Elementary.ProductAbove

@[expose] public section

namespace B0156

open Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker

variable {n : ℕ}

lemma localTerm_mul (A B : TwoQubitMatrix) {i j : Fin n} (hij : i ≠ j) :
    localTerm (A * B) i j = localTerm A i j * localTerm B i j := by
  rw [localTerm_eq_submatrix _ hij, localTerm_eq_submatrix _ hij,
    localTerm_eq_submatrix _ hij, submatrix_mul_equiv, ← mul_kronecker_mul, one_mul]

lemma mulVec_injective_localTerm {M : TwoQubitMatrix} (hM : M.PosDef) {i j : Fin n}
    (hij : i ≠ j) : Function.Injective (localTerm M i j).mulVec := by
  rw [localTerm_eq_submatrix _ hij]
  exact ((hM.kronecker PosDef.one).submatrix (pairSplit i j hij).injective).mulVec_injective

lemma card_le_one_of_nonRedundant {M : TwoQubitMatrix} (hM : M.PosDef)
    {H : Finset (Fin n × Fin n)} (hH : DistinctPairs H) (hN : NonRedundant M H) :
    H.card ≤ 1 := by
  refine card_le_one.mpr fun T hT T' hT' => ?_
  by_contra hne
  obtain ⟨ψ, h0, h1⟩ := hN T hT
  have hψ : ψ = 0 := mulVec_injective_localTerm hM (hH T' hT')
    (by rw [h0 T' hT' (Ne.symm hne), mulVec_zero])
  exact h1 (by rw [hψ, mulVec_zero])

lemma posDef_one_kronecker {B : Matrix (Fin 2) (Fin 2) ℂ} (hB : B.PosDef) :
    ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ B).PosDef :=
  PosDef.one.kronecker hB

lemma posDef_kronecker_one {B : Matrix (Fin 2) (Fin 2) ℂ} (hB : B.PosDef) :
    (B ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosDef :=
  hB.kronecker PosDef.one

lemma left_product_factor (P B : Matrix (Fin 2) (Fin 2) ℂ) :
    P ⊗ₖ B = ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ B) * (P ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  rw [← mul_kronecker_mul, one_mul, mul_one]

lemma right_product_factor (P B : Matrix (Fin 2) (Fin 2) ℂ) :
    B ⊗ₖ P = (B ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ P) := by
  rw [← mul_kronecker_mul, one_mul, mul_one]

lemma localTerm_left_product_eq_zero_iff (P : Matrix (Fin 2) (Fin 2) ℂ)
    {B : Matrix (Fin 2) (Fin 2) ℂ} (hB : B.PosDef) {i j : Fin n} (hij : i ≠ j)
    (ψ : Config n → ℂ) :
    localTerm (P ⊗ₖ B) i j *ᵥ ψ = 0 ↔ siteOperator P i *ᵥ ψ = 0 := by
  rw [left_product_factor, localTerm_mul _ _ hij, ← mulVec_mulVec, localTerm_kronecker_one _ hij]
  constructor
  · intro h
    exact mulVec_injective_localTerm (posDef_one_kronecker hB) hij (by rw [h, mulVec_zero])
  · intro h
    rw [h, mulVec_zero]

lemma localTerm_right_product_eq_zero_iff (P : Matrix (Fin 2) (Fin 2) ℂ)
    {B : Matrix (Fin 2) (Fin 2) ℂ} (hB : B.PosDef) {i j : Fin n} (hij : i ≠ j)
    (ψ : Config n → ℂ) :
    localTerm (B ⊗ₖ P) i j *ᵥ ψ = 0 ↔ siteOperator P j *ᵥ ψ = 0 := by
  rw [right_product_factor, localTerm_mul _ _ hij, ← mulVec_mulVec, one_kronecker_localTerm _ hij]
  constructor
  · intro h
    exact mulVec_injective_localTerm (posDef_kronecker_one hB) hij (by rw [h, mulVec_zero])
  · intro h
    rw [h, mulVec_zero]

lemma card_le_of_nonRedundant_key {M : TwoQubitMatrix} {H : Finset (Fin n × Fin n)}
    (hN : NonRedundant M H) (key : Fin n × Fin n → Fin n)
    (S : Fin n → Operator n)
    (hker : ∀ T ∈ H, ∀ ψ, localTerm M T.1 T.2 *ᵥ ψ = 0 ↔ S (key T) *ᵥ ψ = 0) :
    H.card ≤ n := by
  calc H.card ≤ (univ : Finset (Fin n)).card := by
        refine card_le_card_of_injOn key (fun _ _ => mem_univ _) ?_
        intro T hT T' hT' he
        by_contra hne
        obtain ⟨ψ, h0, h1⟩ := hN T hT
        have h2 := (hker T' hT' ψ).mp (h0 T' hT' (Ne.symm hne))
        rw [← he] at h2
        exact h1 ((hker T hT ψ).mpr h2)
    _ = n := by simp

lemma card_le_of_nonRedundant_left {p : Fin 2 → ℂ} {B : Matrix (Fin 2) (Fin 2) ℂ}
    (hB : B.PosDef) {H : Finset (Fin n × Fin n)} (hH : DistinctPairs H)
    (hN : NonRedundant (vecMulVec p (star p) ⊗ₖ B) H) : H.card ≤ n :=
  card_le_of_nonRedundant_key hN Prod.fst (siteOperator (vecMulVec p (star p)))
    fun T hT ψ => localTerm_left_product_eq_zero_iff _ hB (hH T hT) ψ

lemma card_le_of_nonRedundant_right {p : Fin 2 → ℂ} {B : Matrix (Fin 2) (Fin 2) ℂ}
    (hB : B.PosDef) {H : Finset (Fin n × Fin n)} (hH : DistinctPairs H)
    (hN : NonRedundant (B ⊗ₖ vecMulVec p (star p)) H) : H.card ≤ n :=
  card_le_of_nonRedundant_key hN Prod.snd (siteOperator (vecMulVec p (star p)))
    fun T hT ψ => localTerm_right_product_eq_zero_iff _ hB (hH T hT) ψ

end B0156
