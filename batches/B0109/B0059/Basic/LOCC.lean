module

public import B0059.Basic.Sums

@[expose] public section

namespace B0059

open Matrix Statements
open scoped Kronecker

noncomputable section

section Kraus

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

def HasKraus (Λ : Op (α × β)) : Prop :=
  ∃ (n : ℕ) (P : Fin n → Matrix α α ℂ) (Q : Fin n → Matrix β β ℂ),
    (∀ X, Λ X = ∑ ρ, Ad (P ρ ⊗ₖ Q ρ) X) ∧ ∑ ρ, ((P ρ)ᴴ * P ρ) ⊗ₖ ((Q ρ)ᴴ * Q ρ) = 1

theorem hasKraus_of {R : Type} [Fintype R] {Λ : Op (α × β)} (P : R → Matrix α α ℂ)
    (Q : R → Matrix β β ℂ) (hΛ : ∀ X, Λ X = ∑ ρ, Ad (P ρ ⊗ₖ Q ρ) X)
    (hc : ∑ ρ, ((P ρ)ᴴ * P ρ) ⊗ₖ ((Q ρ)ᴴ * Q ρ) = 1) : HasKraus Λ := by
  refine ⟨Fintype.card R, fun i => P ((Fintype.equivFin R).symm i),
    fun i => Q ((Fintype.equivFin R).symm i), fun X => ?_, ?_⟩
  · rw [hΛ X]
    exact Fintype.sum_equiv (Fintype.equivFin R) _ _ fun ρ => by
      simp only [Equiv.symm_apply_apply]
  · exact (Fintype.sum_equiv (Fintype.equivFin R).symm _ _ fun _ => rfl).trans hc

theorem IsLOCC.hasKraus {Λ : Op (α × β)} (h : IsLOCC Λ) : HasKraus Λ := by
  induction h with
  | product r s K L hK hL =>
    refine hasKraus_of (fun p : Fin r × Fin s => K p.1) (fun p => L p.2) (fun X => ?_) ?_
    · show ∑ l, ∑ m, (K l ⊗ₖ L m) * X * (K l ⊗ₖ L m)ᴴ =
        ∑ p : Fin r × Fin s, Ad (K p.1 ⊗ₖ L p.2) X
      rw [Fintype.sum_prod_type]
      rfl
    · rw [Fintype.sum_prod_type]
      dsimp only
      simp only [← kronecker_sum, ← sum_kronecker, hK, hL, one_kronecker_one]
  | alice n r K Λ hK _ ih =>
    choose N P Q hPQ hc using ih
    refine hasKraus_of (fun x : (Σ i : Fin n, Fin (N i) × Fin r) => P x.1 x.2.1 * K x.1 x.2.2)
      (fun x => Q x.1 x.2.1) (fun X => ?_) ?_
    · show ∑ i, Λ i (∑ l, (K i l ⊗ₖ (1 : Matrix β β ℂ)) * X *
        (K i l ⊗ₖ (1 : Matrix β β ℂ))ᴴ) = _
      rw [Fintype.sum_sigma]
      dsimp only
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hPQ i, Fintype.sum_prod_type]
      dsimp only
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [ad_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      exact (ad_kron_ad (P i ρ) (K i l) (Q i ρ) 1 X).trans (by rw [Matrix.mul_one])
    · rw [Fintype.sum_sigma]
      dsimp only
      have e : ∀ i, ∑ y : Fin (N i) × Fin r,
          ((P i y.1 * K i y.2)ᴴ * (P i y.1 * K i y.2)) ⊗ₖ ((Q i y.1)ᴴ * Q i y.1) =
            ∑ l, ((K i l)ᴴ * K i l) ⊗ₖ (1 : Matrix β β ℂ) := by
        intro i
        rw [Fintype.sum_prod_type]
        dsimp only
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        have h1 : ∀ ρ, ((P i ρ * K i l)ᴴ * (P i ρ * K i l)) ⊗ₖ ((Q i ρ)ᴴ * Q i ρ) =
            ((K i l)ᴴ ⊗ₖ (1 : Matrix β β ℂ)) * (((P i ρ)ᴴ * P i ρ) ⊗ₖ ((Q i ρ)ᴴ * Q i ρ)) *
              (K i l ⊗ₖ (1 : Matrix β β ℂ)) := by
          intro ρ
          rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
            conjTranspose_mul]
          simp only [Matrix.mul_assoc]
        simp only [h1]
        rw [← Matrix.sum_mul, ← Matrix.mul_sum, hc i, Matrix.mul_one, ← mul_kronecker_mul,
          Matrix.one_mul]
      simp only [e, ← sum_kronecker, hK, one_kronecker_one]
  | bob n r L Λ hL _ ih =>
    choose N P Q hPQ hc using ih
    refine hasKraus_of (fun x : (Σ i : Fin n, Fin (N i) × Fin r) => P x.1 x.2.1)
      (fun x => Q x.1 x.2.1 * L x.1 x.2.2) (fun X => ?_) ?_
    · show ∑ i, Λ i (∑ l, ((1 : Matrix α α ℂ) ⊗ₖ L i l) * X *
        ((1 : Matrix α α ℂ) ⊗ₖ L i l)ᴴ) = _
      rw [Fintype.sum_sigma]
      dsimp only
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hPQ i, Fintype.sum_prod_type]
      dsimp only
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [ad_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      exact (ad_kron_ad (P i ρ) 1 (Q i ρ) (L i l) X).trans (by rw [Matrix.mul_one])
    · rw [Fintype.sum_sigma]
      dsimp only
      have e : ∀ i, ∑ y : Fin (N i) × Fin r,
          ((P i y.1)ᴴ * P i y.1) ⊗ₖ ((Q i y.1 * L i y.2)ᴴ * (Q i y.1 * L i y.2)) =
            ∑ l, (1 : Matrix α α ℂ) ⊗ₖ ((L i l)ᴴ * L i l) := by
        intro i
        rw [Fintype.sum_prod_type]
        dsimp only
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        have h1 : ∀ ρ, ((P i ρ)ᴴ * P i ρ) ⊗ₖ ((Q i ρ * L i l)ᴴ * (Q i ρ * L i l)) =
            ((1 : Matrix α α ℂ) ⊗ₖ (L i l)ᴴ) * (((P i ρ)ᴴ * P i ρ) ⊗ₖ ((Q i ρ)ᴴ * Q i ρ)) *
              ((1 : Matrix α α ℂ) ⊗ₖ L i l) := by
          intro ρ
          rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
            conjTranspose_mul]
          simp only [Matrix.mul_assoc]
        simp only [h1]
        rw [← Matrix.sum_mul, ← Matrix.mul_sum, hc i, Matrix.mul_one, ← mul_kronecker_mul,
          Matrix.one_mul]
      simp only [e, ← kronecker_sum, hL, one_kronecker_one]

theorem IsLOCC.ad_kron (P : Matrix α α ℂ) (Q : Matrix β β ℂ) (hP : Pᴴ * P = 1)
    (hQ : Qᴴ * Q = 1) : IsLOCC (fun X => Ad (P ⊗ₖ Q) X) := by
  convert IsLOCC.product 1 1 (fun _ => P) (fun _ => Q) (by simpa using hP) (by simpa using hQ)
    using 1
  funext X
  simp [Ad]

theorem IsLOCC.alice_round {O : Type} [Fintype O] (K : O → Matrix α α ℂ)
    (hK : ∑ o, (K o)ᴴ * K o = 1) (Λ : O → Op (α × β)) (hΛ : ∀ o, IsLOCC (Λ o)) :
    IsLOCC (fun X => ∑ o, Λ o (Ad (K o ⊗ₖ (1 : Matrix β β ℂ)) X)) := by
  have hc : ∑ i : Fin (Fintype.card O), ∑ _l : Fin 1,
      (K ((Fintype.equivFin O).symm i))ᴴ * K ((Fintype.equivFin O).symm i) = 1 := by
    simp only [Fin.sum_univ_one]
    exact (Fintype.sum_equiv (Fintype.equivFin O).symm _ _ fun _ => rfl).trans hK
  convert IsLOCC.alice (Fintype.card O) 1 (fun i _ => K ((Fintype.equivFin O).symm i))
    (fun i => Λ ((Fintype.equivFin O).symm i)) hc (fun i => hΛ _) using 1
  funext X
  simp only [Fin.sum_univ_one]
  refine (Fintype.sum_equiv (Fintype.equivFin O).symm _ _ ?_).symm
  intro i
  rfl

theorem IsLOCC.bob_round {O : Type} [Fintype O] (L : O → Matrix β β ℂ)
    (hL : ∑ o, (L o)ᴴ * L o = 1) (Λ : O → Op (α × β)) (hΛ : ∀ o, IsLOCC (Λ o)) :
    IsLOCC (fun X => ∑ o, Λ o (Ad ((1 : Matrix α α ℂ) ⊗ₖ L o) X)) := by
  have hc : ∑ i : Fin (Fintype.card O), ∑ _l : Fin 1,
      (L ((Fintype.equivFin O).symm i))ᴴ * L ((Fintype.equivFin O).symm i) = 1 := by
    simp only [Fin.sum_univ_one]
    exact (Fintype.sum_equiv (Fintype.equivFin O).symm _ _ fun _ => rfl).trans hL
  convert IsLOCC.bob (Fintype.card O) 1 (fun i _ => L ((Fintype.equivFin O).symm i))
    (fun i => Λ ((Fintype.equivFin O).symm i)) hc (fun i => hΛ _) using 1
  funext X
  simp only [Fin.sum_univ_one]
  refine (Fintype.sum_equiv (Fintype.equivFin O).symm _ _ ?_).symm
  intro i
  rfl

theorem isLOCC_sixRound {O₁ O₂ O₃ O₄ O₅ : Type} [Fintype O₁] [Fintype O₂] [Fintype O₃]
    [Fintype O₄] [Fintype O₅] (M₁ : O₁ → Matrix α α ℂ) (M₂ : O₁ → O₂ → Matrix β β ℂ)
    (M₃ : O₂ → O₃ → Matrix α α ℂ) (M₄ : O₃ → O₄ → Matrix β β ℂ)
    (M₅ : O₄ → O₅ → Matrix α α ℂ) (M₆ : O₅ → Matrix β β ℂ)
    (h₁ : ∑ o, (M₁ o)ᴴ * M₁ o = 1) (h₂ : ∀ o₁, ∑ o, (M₂ o₁ o)ᴴ * M₂ o₁ o = 1)
    (h₃ : ∀ o₂, ∑ o, (M₃ o₂ o)ᴴ * M₃ o₂ o = 1) (h₄ : ∀ o₃, ∑ o, (M₄ o₃ o)ᴴ * M₄ o₃ o = 1)
    (h₅ : ∀ o₄, ∑ o, (M₅ o₄ o)ᴴ * M₅ o₄ o = 1) (h₆ : ∀ o₅, (M₆ o₅)ᴴ * M₆ o₅ = 1) :
    ∃ Λ : Op (α × β), IsLOCC Λ ∧ ∀ X, Λ X = ∑ o : O₁ × O₂ × O₃ × O₄ × O₅,
      Ad ((M₅ o.2.2.2.1 o.2.2.2.2 * M₃ o.2.1 o.2.2.1 * M₁ o.1) ⊗ₖ
        (M₆ o.2.2.2.2 * M₄ o.2.2.1 o.2.2.2.1 * M₂ o.1 o.2.1)) X := by
  have k₅ : ∀ o₅, IsLOCC (fun X => Ad ((1 : Matrix α α ℂ) ⊗ₖ M₆ o₅) X) :=
    fun o₅ => IsLOCC.ad_kron 1 (M₆ o₅) (by simp) (h₆ o₅)
  have k₄ : ∀ o₄, IsLOCC (fun X => ∑ o₅, Ad ((1 : Matrix α α ℂ) ⊗ₖ M₆ o₅)
      (Ad (M₅ o₄ o₅ ⊗ₖ (1 : Matrix β β ℂ)) X)) :=
    fun o₄ => IsLOCC.alice_round (M₅ o₄) (h₅ o₄) _ k₅
  have k₃ : ∀ o₃, IsLOCC (fun X => ∑ o₄, ∑ o₅, Ad ((1 : Matrix α α ℂ) ⊗ₖ M₆ o₅)
      (Ad (M₅ o₄ o₅ ⊗ₖ (1 : Matrix β β ℂ)) (Ad ((1 : Matrix α α ℂ) ⊗ₖ M₄ o₃ o₄) X))) :=
    fun o₃ => IsLOCC.bob_round (M₄ o₃) (h₄ o₃) _ k₄
  have k₂ : ∀ o₂, IsLOCC (fun X => ∑ o₃, ∑ o₄, ∑ o₅, Ad ((1 : Matrix α α ℂ) ⊗ₖ M₆ o₅)
      (Ad (M₅ o₄ o₅ ⊗ₖ (1 : Matrix β β ℂ)) (Ad ((1 : Matrix α α ℂ) ⊗ₖ M₄ o₃ o₄)
        (Ad (M₃ o₂ o₃ ⊗ₖ (1 : Matrix β β ℂ)) X)))) :=
    fun o₂ => IsLOCC.alice_round (M₃ o₂) (h₃ o₂) _ k₃
  have k₁ : ∀ o₁, IsLOCC (fun X => ∑ o₂, ∑ o₃, ∑ o₄, ∑ o₅, Ad ((1 : Matrix α α ℂ) ⊗ₖ M₆ o₅)
      (Ad (M₅ o₄ o₅ ⊗ₖ (1 : Matrix β β ℂ)) (Ad ((1 : Matrix α α ℂ) ⊗ₖ M₄ o₃ o₄)
        (Ad (M₃ o₂ o₃ ⊗ₖ (1 : Matrix β β ℂ)) (Ad ((1 : Matrix α α ℂ) ⊗ₖ M₂ o₁ o₂) X))))) :=
    fun o₁ => IsLOCC.bob_round (M₂ o₁) (h₂ o₁) _ k₂
  refine ⟨_, IsLOCC.alice_round M₁ h₁ _ k₁, fun X => ?_⟩
  simp only [Fintype.sum_prod_type, ad_kron_ad, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]

theorem isLOCC_threeRound {O₁ O₂ : Type} [Fintype O₁] [Fintype O₂] (M₁ : O₁ → Matrix α α ℂ)
    (M₂ : O₁ → O₂ → Matrix β β ℂ) (M₃ : O₂ → Matrix α α ℂ) (h₁ : ∑ o, (M₁ o)ᴴ * M₁ o = 1)
    (h₂ : ∀ o₁, ∑ o, (M₂ o₁ o)ᴴ * M₂ o₁ o = 1) (h₃ : ∀ o₂, (M₃ o₂)ᴴ * M₃ o₂ = 1) :
    ∃ Λ : Op (α × β), IsLOCC Λ ∧
      ∀ X, Λ X = ∑ o : O₁ × O₂, Ad ((M₃ o.2 * M₁ o.1) ⊗ₖ M₂ o.1 o.2) X := by
  have k₂ : ∀ o₂, IsLOCC (fun X => Ad (M₃ o₂ ⊗ₖ (1 : Matrix β β ℂ)) X) :=
    fun o₂ => IsLOCC.ad_kron (M₃ o₂) 1 (h₃ o₂) (by simp)
  have k₁ : ∀ o₁, IsLOCC (fun X => ∑ o₂, Ad (M₃ o₂ ⊗ₖ (1 : Matrix β β ℂ))
      (Ad ((1 : Matrix α α ℂ) ⊗ₖ M₂ o₁ o₂) X)) :=
    fun o₁ => IsLOCC.bob_round (M₂ o₁) (h₂ o₁) _ k₂
  refine ⟨_, IsLOCC.alice_round M₁ h₁ _ k₁, fun X => ?_⟩
  simp only [Fintype.sum_prod_type, ad_kron_ad, Matrix.one_mul, Matrix.mul_one]

end Kraus

section Reindex

theorem reindex_sum {ι ι' Q : Type} (e : ι ≃ ι') (s : Finset Q) (A : Q → Matrix ι ι ℂ) :
    Matrix.reindex e e (∑ q ∈ s, A q) = ∑ q ∈ s, Matrix.reindex e e (A q) := by
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sum_apply]

theorem reindex_ad' {ι ι' : Type} [Fintype ι] [Fintype ι'] (e : ι ≃ ι') (M Y : Matrix ι ι ℂ) :
    Matrix.reindex e e (Ad M Y) = Ad (Matrix.reindex e e M) (Matrix.reindex e e Y) := by
  simp only [Ad, Matrix.reindex_apply, conjTranspose_submatrix, Matrix.submatrix_mul_equiv]

theorem reindex_one' {ι ι' : Type} [DecidableEq ι] [DecidableEq ι'] (e : ι ≃ ι') :
    Matrix.reindex e e (1 : Matrix ι ι ℂ) = 1 := by
  rw [Matrix.reindex_apply, Matrix.submatrix_one_equiv]

theorem reindex_gram {ι ι' : Type} [Fintype ι] [Fintype ι'] (e : ι ≃ ι') (K : Matrix ι ι ℂ) :
    (Matrix.reindex e e K)ᴴ * Matrix.reindex e e K = Matrix.reindex e e (Kᴴ * K) := by
  simp only [Matrix.reindex_apply, conjTranspose_submatrix, Matrix.submatrix_mul_equiv]

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

theorem IsLOCC.reindex {α' β' : Type} [Fintype α'] [DecidableEq α'] [Fintype β']
    [DecidableEq β'] (eα : α ≃ α') (eβ : β ≃ β') {Λ : Op (α × β)} (h : IsLOCC Λ) :
    IsLOCC fun X => Matrix.reindex (eα.prodCongr eβ) (eα.prodCongr eβ)
      (Λ (Matrix.reindex (eα.prodCongr eβ).symm (eα.prodCongr eβ).symm X)) := by
  induction h with
  | product r s K L hK hL =>
    have hK' : ∑ l, (Matrix.reindex eα eα (K l))ᴴ * Matrix.reindex eα eα (K l) = 1 := by
      simp only [reindex_gram, ← reindex_sum, hK, reindex_one']
    have hL' : ∑ m, (Matrix.reindex eβ eβ (L m))ᴴ * Matrix.reindex eβ eβ (L m) = 1 := by
      simp only [reindex_gram, ← reindex_sum, hL, reindex_one']
    convert IsLOCC.product r s (fun l => Matrix.reindex eα eα (K l))
      (fun m => Matrix.reindex eβ eβ (L m)) hK' hL' using 1
    funext X
    dsimp only
    rw [reindex_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [reindex_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    refine (reindex_ad' _ (K l ⊗ₖ L m) _).trans ?_
    rw [← Matrix.reindex_symm, Equiv.apply_symm_apply, ← kroneckerMap_reindex]
    rfl
  | alice n r K Λ hK _ ih =>
    have hK' : ∑ i, ∑ l, (Matrix.reindex eα eα (K i l))ᴴ * Matrix.reindex eα eα (K i l) = 1 := by
      simp only [reindex_gram, ← reindex_sum, hK, reindex_one']
    convert IsLOCC.alice n r (fun i l => Matrix.reindex eα eα (K i l)) _ hK' ih using 1
    funext X
    dsimp only
    rw [reindex_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 2
    rw [reindex_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hk : Matrix.reindex (eα.prodCongr eβ).symm (eα.prodCongr eβ).symm
        (Matrix.reindex eα eα (K i l) ⊗ₖ (1 : Matrix β' β' ℂ)) =
          K i l ⊗ₖ (1 : Matrix β β ℂ) := by
      rw [← reindex_one' eβ, kroneckerMap_reindex, ← Matrix.reindex_symm, Equiv.symm_apply_apply]
    refine ((reindex_ad' (eα.prodCongr eβ).symm _ X).trans ?_).symm
    rw [hk]
    rfl
  | bob n r L Λ hL _ ih =>
    have hL' : ∑ i, ∑ l, (Matrix.reindex eβ eβ (L i l))ᴴ * Matrix.reindex eβ eβ (L i l) = 1 := by
      simp only [reindex_gram, ← reindex_sum, hL, reindex_one']
    convert IsLOCC.bob n r (fun i l => Matrix.reindex eβ eβ (L i l)) _ hL' ih using 1
    funext X
    dsimp only
    rw [reindex_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 2
    rw [reindex_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hk : Matrix.reindex (eα.prodCongr eβ).symm (eα.prodCongr eβ).symm
        ((1 : Matrix α' α' ℂ) ⊗ₖ Matrix.reindex eβ eβ (L i l)) =
          (1 : Matrix α α ℂ) ⊗ₖ L i l := by
      rw [← reindex_one' eα, kroneckerMap_reindex, ← Matrix.reindex_symm, Equiv.symm_apply_apply]
    refine ((reindex_ad' (eα.prodCongr eβ).symm _ X).trans ?_).symm
    rw [hk]
    rfl

end Reindex

section Channels

variable {A B : Type}

def finAnc (A A' : Type) [Fintype A'] : A × A' ≃ A × Fin (Fintype.card A') :=
  (Equiv.refl A).prodCongr (Fintype.equivFin A')

theorem traceAnc_reindex {A' B' : Type} [Fintype A'] [Fintype B']
    (Y : Matrix ((A × A') × (B × B')) ((A × A') × (B × B')) ℂ) :
    traceAnc (Matrix.reindex ((finAnc A A').prodCongr (finAnc B B'))
      ((finAnc A A').prodCongr (finAnc B B')) Y) = traceAnc Y := by
  ext p q
  simp only [traceAnc, finAnc, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.prodCongr_symm,
    Equiv.prodCongr_apply, Equiv.refl_symm]
  exact Fintype.sum_equiv (Fintype.equivFin A').symm _ _ fun i =>
    Fintype.sum_equiv (Fintype.equivFin B').symm _ _ fun j => rfl

theorem embedAnc_reindex {A' B' : Type} [Fintype A'] [Fintype B'] (X : Matrix (A × B) (A × B) ℂ)
    (a : A' → ℂ) (b : B' → ℂ) :
    Matrix.reindex ((finAnc A A').prodCongr (finAnc B B')).symm
      ((finAnc A A').prodCongr (finAnc B B')).symm
      (embedAnc X (a ∘ (Fintype.equivFin A').symm) (b ∘ (Fintype.equivFin B').symm)) =
        embedAnc X a b := by
  ext ⟨⟨x, i⟩, ⟨y, j⟩⟩ ⟨⟨x', i'⟩, ⟨y', j'⟩⟩
  simp [embedAnc, finAnc]

theorem isLOCCChannel_of [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {A' B' : Type}
    [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B'] {Λ : Op ((A × A') × (B × B'))}
    (hΛ : IsLOCC Λ) (a : A' → ℂ) (b : B' → ℂ) (ha : sqNorm a = 1) (hb : sqNorm b = 1) :
    IsLOCCChannel fun X => traceAnc (Λ (embedAnc X a b)) := by
  refine ⟨Fintype.card A', Fintype.card B', _, a ∘ (Fintype.equivFin A').symm,
    b ∘ (Fintype.equivFin B').symm, IsLOCC.reindex (finAnc A A') (finAnc B B') hΛ, ?_, ?_,
    fun X => ?_⟩
  · exact (Fintype.sum_equiv (Fintype.equivFin A').symm _ _ fun _ => rfl).trans ha
  · exact (Fintype.sum_equiv (Fintype.equivFin B').symm _ _ fun _ => rfl).trans hb
  · dsimp only
    rw [embedAnc_reindex, traceAnc_reindex]

def embedVec [DecidableEq A] {A' : Type} (a : A' → ℂ) : Matrix (A × A') A ℂ :=
  fun z x => if z.1 = x then a z.2 else 0

def rowSel {A' κ : Type} (i : A') (M : Matrix (A × A') κ ℂ) : Matrix A κ ℂ :=
  fun x y => M (x, i) y

theorem embedVec_kron_mul [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {A' B' κ : Type}
    (a : A' → ℂ) (b : B' → ℂ) (Z : Matrix (A × B) κ ℂ) (u : (A × A') × (B × B')) (s : κ) :
    ((embedVec (A := A) a ⊗ₖ embedVec (A := B) b) * Z) u s =
      a u.1.2 * b u.2.2 * Z (u.1.1, u.2.1) s := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (u.1.1, u.2.1)]
  · simp [embedVec, kroneckerMap_apply]
  · rintro ⟨x, y⟩ _ hxy
    simp only [kroneckerMap_apply, embedVec]
    by_cases hx : u.1.1 = x
    · have hy : u.2.1 ≠ y := fun hy => hxy (by rw [← hx, ← hy])
      simp [hy]
    · simp [hx]
  · simp

theorem mul_embedVec_kron_conj [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {A' B' κ : Type} (a : A' → ℂ) (b : B' → ℂ) (Y : Matrix κ (A × B) ℂ) (u : κ)
    (v : (A × A') × (B × B')) :
    (Y * (embedVec (A := A) a ⊗ₖ embedVec (A := B) b)ᴴ) u v =
      star (a v.1.2 * b v.2.2) * Y u (v.1.1, v.2.1) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (v.1.1, v.2.1)]
  · simp only [conjTranspose_apply, kroneckerMap_apply, embedVec, ite_true, star_mul']
    ring
  · rintro ⟨x, y⟩ _ hxy
    simp only [conjTranspose_apply, kroneckerMap_apply, embedVec]
    by_cases hx : v.1.1 = x
    · have hy : v.2.1 ≠ y := fun hy => hxy (by rw [← hx, ← hy])
      simp [hy]
    · simp [hx]
  · simp

theorem embedAnc_eq_ad [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {A' B' : Type}
    (X : Matrix (A × B) (A × B) ℂ) (a : A' → ℂ) (b : B' → ℂ) :
    embedAnc X a b = Ad (embedVec (A := A) a ⊗ₖ embedVec (A := B) b) X := by
  ext u v
  rw [Ad, mul_embedVec_kron_conj, embedVec_kron_mul]
  simp only [embedAnc, star_mul']
  ring

theorem traceAnc_ad_kron [Fintype A] [Fintype B] {A' B' : Type} [Fintype A'] [Fintype B']
    (M1 : Matrix (A × A') A ℂ) (M2 : Matrix (B × B') B ℂ) (X : Matrix (A × B) (A × B) ℂ) :
    traceAnc (Ad (M1 ⊗ₖ M2) X) = ∑ i, ∑ j, Ad (rowSel i M1 ⊗ₖ rowSel j M2) X := by
  ext u v
  simp only [traceAnc, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rfl

theorem traceAnc_sum {A' B' Q : Type} [Fintype A'] [Fintype B'] (s : Finset Q)
    (Y : Q → Matrix ((A × A') × (B × B')) ((A × A') × (B × B')) ℂ) :
    traceAnc (∑ q ∈ s, Y q) = ∑ q ∈ s, traceAnc (Y q) := by
  ext p q
  simp only [traceAnc, Matrix.sum_apply]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]

theorem embedVec_gram [Fintype A] [DecidableEq A] {A' : Type} [Fintype A'] (a : A' → ℂ) :
    (embedVec (A := A) a)ᴴ * embedVec a = (sqNorm a : ℂ) • (1 : Matrix A A ℂ) := by
  ext x x'
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single x]
  · by_cases h : x = x'
    · subst h
      have e : ∀ i, (embedVec (A := A) a)ᴴ x (x, i) * embedVec a (x, i) x =
          ((‖a i‖ ^ 2 : ℝ) : ℂ) := by
        intro i
        simp only [conjTranspose_apply, embedVec, ite_true]
        exact star_mul_self_eq (a i)
      simp only [e, sqNorm, Complex.ofReal_sum, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
        mul_one]
    · simp [embedVec, h]
  · intro y _ hy
    simp [embedVec, hy]
  · simp

theorem sum_rowSel_gram [Fintype A] {A' κ : Type} [Fintype A'] (M : Matrix (A × A') κ ℂ) :
    ∑ i, (rowSel i M)ᴴ * rowSel i M = Mᴴ * M := by
  ext x y
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, rowSel]
  rw [Fintype.sum_prod_type, Finset.sum_comm]

theorem isSEPStar_of_kraus [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {T : Type}
    [Fintype T] {G : Op (A × B)} (P : T → Matrix A A ℂ) (Q : T → Matrix B B ℂ)
    (hG : ∀ X, G X = ∑ t, Ad (P t ⊗ₖ Q t) X)
    (hc : ∑ t, ((P t)ᴴ * P t) ⊗ₖ ((Q t)ᴴ * Q t) = 1) : IsSEPStar G := by
  refine ⟨Fintype.card T, fun i l => if i = 0 then P ((Fintype.equivFin T).symm l) else 0,
    fun i l => if i = 0 then Q ((Fintype.equivFin T).symm l) else 0, fun _ => 1,
    fun _ => by simp, ?_, fun X => ?_⟩
  · convert hasSum_ite_eq (0 : ℕ) (1 : Matrix (A × B) (A × B) ℂ) using 1
    funext i
    by_cases hi : i = 0
    · subst hi
      simp only [ite_true]
      exact (Fintype.sum_equiv (Fintype.equivFin T).symm _ _ fun _ => rfl).trans hc
    · simp [hi]
  · convert hasSum_ite_eq (0 : ℕ) (G X) using 1
    funext i
    by_cases hi : i = 0
    · subst hi
      simp only [ite_true, Complex.ofReal_one, one_smul]
      rw [hG X]
      exact Fintype.sum_equiv (Fintype.equivFin T).symm _ _ fun _ => rfl
    · simp [hi]

theorem IsLOCCChannel.isSEPStar [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] {G : Op (A × B)} (h : IsLOCCChannel G) : IsSEPStar G := by
  obtain ⟨p, q, Λ, a, b, hΛ, ha, hb, hG⟩ := h
  obtain ⟨n, P, Q, hK, hc⟩ := IsLOCC.hasKraus hΛ
  have ha' : sqNorm a = 1 := ha
  have hb' : sqNorm b = 1 := hb
  refine isSEPStar_of_kraus
    (fun t : Fin n × Fin p × Fin q => rowSel t.2.1 (P t.1 * embedVec (A := A) a))
    (fun t => rowSel t.2.2 (Q t.1 * embedVec (A := B) b)) (fun X => ?_) ?_
  · rw [hG X, hK, traceAnc_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [embedAnc_eq_ad, ad_ad, ← mul_kronecker_mul, traceAnc_ad_kron, Fintype.sum_prod_type]
  · rw [Fintype.sum_prod_type]
    dsimp only
    have e : ∀ ρ, ∑ y : Fin p × Fin q,
        ((rowSel y.1 (P ρ * embedVec (A := A) a))ᴴ * rowSel y.1 (P ρ * embedVec (A := A) a)) ⊗ₖ
          ((rowSel y.2 (Q ρ * embedVec (A := B) b))ᴴ * rowSel y.2 (Q ρ * embedVec (A := B) b)) =
        (embedVec (A := A) a ⊗ₖ embedVec (A := B) b)ᴴ * (((P ρ)ᴴ * P ρ) ⊗ₖ ((Q ρ)ᴴ * Q ρ)) *
          (embedVec (A := A) a ⊗ₖ embedVec (A := B) b) := by
      intro ρ
      rw [Fintype.sum_prod_type]
      dsimp only
      simp only [← kronecker_sum, ← sum_kronecker, sum_rowSel_gram]
      rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul]
      simp only [conjTranspose_mul, Matrix.mul_assoc]
    simp only [e]
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, hc, Matrix.mul_one, conjTranspose_kronecker,
      ← mul_kronecker_mul, embedVec_gram, embedVec_gram, ha', hb']
    simp

end Channels

end

end B0059
