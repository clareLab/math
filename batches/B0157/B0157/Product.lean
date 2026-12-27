module

public import B0157.Statements.Main
public import B0061.RankFunction.Kronecker
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace B0157

open Finset Matrix B0034.Statements B0061.Statements B0061 B0157.Statements
open scoped Kronecker

variable {K : Type*} [Field K]

section Family

variable {τ : Type*} [Fintype τ] [DecidableEq τ] {d : τ → ℕ}

def kronFamily (A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) K) :
    Matrix (∀ i, Fin (d i)) (∀ i, Fin (d i)) K :=
  Matrix.of fun x y => ∏ i, A i (x i) (y i)

theorem kronFamily_mul (A B : ∀ i, Matrix (Fin (d i)) (Fin (d i)) K) :
    kronFamily A * kronFamily B = kronFamily fun i => A i * B i := by
  ext x y
  rw [Matrix.mul_apply]
  simp only [kronFamily, of_apply, Matrix.mul_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  exact Finset.sum_congr rfl fun z _ => (Finset.prod_mul_distrib).symm

omit [DecidableEq τ] in
theorem kronFamily_one : kronFamily (fun i => (1 : Matrix (Fin (d i)) (Fin (d i)) K)) = 1 := by
  ext x y
  rw [Matrix.one_apply]
  simp only [kronFamily, of_apply, Matrix.one_apply]
  rw [Fintype.prod_boole]
  by_cases h : x = y
  · simp [h]
  · rw [ite_eq_right h, ite_eq_right]
    exact fun hall => h (funext hall)

theorem kronFamily_isUnit {A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) K} (hA : ∀ i, IsUnit (A i)) :
    IsUnit (kronFamily A) := by
  have h : kronFamily A * kronFamily (fun i => (A i)⁻¹) = 1 := by
    rw [kronFamily_mul]
    have e : ∀ i, A i * (A i)⁻¹ = 1 := fun i =>
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hA i))
    simp only [e]
    exact kronFamily_one
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_right_inverse h)

omit [DecidableEq τ] in
theorem kronFamily_submatrix_piCongrLeft {σ : Type*} [Fintype σ] [DecidableEq σ] (e : σ ≃ τ)
    (A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) K) :
    (kronFamily A).submatrix (Equiv.piCongrLeft (fun i => Fin (d i)) e)
      (Equiv.piCongrLeft (fun i => Fin (d i)) e) = kronFamily fun j => A (e j) := by
  ext x y
  simp only [kronFamily, submatrix_apply, of_apply]
  rw [← e.prod_comp]
  simp only [Equiv.piCongrLeft_apply_apply]

theorem normExpRank_kronFamily_congr {σ : Type*} [Fintype σ] [DecidableEq σ] (e : σ ≃ τ)
    (A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) K) (s t : ℝ) :
    normExpRank (kronFamily fun j => A (e j)) s t = normExpRank (kronFamily A) s t := by
  rw [← kronFamily_submatrix_piCongrLeft e A, normExpRank_submatrix]

end Family

section Sum

variable {σ ρ : Type*} [Fintype σ] [DecidableEq σ] [Fintype ρ] [DecidableEq ρ]

omit [DecidableEq σ] [DecidableEq ρ] in
theorem kronFamily_submatrix_sumPiEquivProdPi {d : σ ⊕ ρ → ℕ}
    (A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) K) :
    (kronFamily A).submatrix (Equiv.sumPiEquivProdPi fun i => Fin (d i)).symm
        (Equiv.sumPiEquivProdPi fun i => Fin (d i)).symm =
      kronFamily (fun a => A (Sum.inl a)) ⊗ₖ kronFamily (fun b => A (Sum.inr b)) := by
  ext ⟨x, x'⟩ ⟨y, y'⟩
  simp only [kronFamily, submatrix_apply, of_apply, kroneckerMap_apply, Fintype.prod_sum_type]
  rfl

theorem normExpRank_kronFamily_sum {d : σ ⊕ ρ → ℕ} (A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) K)
    (s t : ℝ) :
    normExpRank (kronFamily (fun a => A (Sum.inl a)) ⊗ₖ kronFamily (fun b => A (Sum.inr b))) s t =
      normExpRank (kronFamily A) s t := by
  rw [← kronFamily_submatrix_sumPiEquivProdPi, normExpRank_submatrix]

end Sum

section Kronecker

variable {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
  [Fintype ι₃] [DecidableEq ι₃]

omit [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] in
theorem kronecker_submatrix_prodComm (P : Matrix ι₁ ι₁ K) (Q : Matrix ι₂ ι₂ K) :
    (Q ⊗ₖ P).submatrix (Equiv.prodComm ι₁ ι₂) (Equiv.prodComm ι₁ ι₂) = P ⊗ₖ Q := by
  ext ⟨i, y⟩ ⟨j, z⟩
  simp [mul_comm]

theorem normExpRank_kronecker_comm (P : Matrix ι₁ ι₁ K) (Q : Matrix ι₂ ι₂ K) (s t : ℝ) :
    normExpRank (Q ⊗ₖ P) s t = normExpRank (P ⊗ₖ Q) s t := by
  rw [← kronecker_submatrix_prodComm P Q, normExpRank_submatrix]

theorem normExpRank_kronecker_congr_left (P : Matrix ι₁ ι₁ K) (e : ι₃ ≃ ι₁) (Q : Matrix ι₂ ι₂ K)
    (s t : ℝ) : normExpRank (P.submatrix e e ⊗ₖ Q) s t = normExpRank (P ⊗ₖ Q) s t := by
  have h : (P ⊗ₖ Q).submatrix (Equiv.prodCongr e (Equiv.refl ι₂))
      (Equiv.prodCongr e (Equiv.refl ι₂)) = P.submatrix e e ⊗ₖ Q := by
    ext ⟨i, y⟩ ⟨j, z⟩
    simp
  rw [← h, normExpRank_submatrix]

theorem expRank_kron_univ_left' {P : Matrix ι₁ ι₁ K} (hP : IsUnit P) (Q : Matrix ι₂ ι₂ K) (t : ℝ)
    (S' : Finset ι₂) :
    expRank (P ⊗ₖ Q) t ((univ : Finset ι₁) ×ˢ S') = Fintype.card ι₁ * expRank Q t S' := by
  unfold expRank
  simp only [cfgRank_kron_univ_left hP, Nat.cast_sum]
  rw [bern_sum_rowSlice t (fun _ T' => (cfgRank Q S' T' : ℝ)), Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]

theorem normExpRank_le_kronecker_right {P : Matrix ι₁ ι₁ K} (hP : IsUnit P) [Nonempty ι₁]
    (Q : Matrix ι₂ ι₂ K) {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    normExpRank Q s t ≤ normExpRank (P ⊗ₖ Q) s t := by
  have h := interpMean_mono (F := expRank (P ⊗ₖ Q) t) (expRank_submodular _ ht0 ht1) hs0 hs1
    (Finset.empty_subset univ)
  rw [interpMean_empty, interpMean_univ] at h
  simp only [expRank_kron_univ_left' hP] at h
  rw [bern_const_mul] at h
  unfold normExpRank
  rw [Fintype.card_prod, Nat.cast_mul]
  rcases Nat.eq_zero_or_pos (Fintype.card ι₂) with hκ | hκ
  · rw [hκ]
    simp
  · have hnR : (0 : ℝ) < Fintype.card ι₂ := Nat.cast_pos.mpr hκ
    have hdR : (0 : ℝ) < Fintype.card ι₁ := Nat.cast_pos.mpr Fintype.card_pos
    rw [div_le_div_iff₀ hnR (mul_pos hdR hnR)]
    nlinarith [mul_le_mul_of_nonneg_right h hnR.le]

theorem normExpRank_le_kronecker_left (P : Matrix ι₁ ι₁ K) {Q : Matrix ι₂ ι₂ K} (hQ : IsUnit Q)
    [Nonempty ι₂] {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    normExpRank P s t ≤ normExpRank (P ⊗ₖ Q) s t := by
  rw [← normExpRank_kronecker_comm P Q]
  exact normExpRank_le_kronecker_right hQ P hs0 hs1 ht0 ht1

end Kronecker

section Subproduct

variable {τ : Type*} [Fintype τ] [DecidableEq τ] {d : τ → ℕ}

def subKron (A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) K) (S : Finset τ) :
    Matrix (∀ i : S, Fin (d i)) (∀ i : S, Fin (d i)) K :=
  kronFamily fun i : S => A i

omit [Fintype τ] in
theorem subKron_isUnit {A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) K} (hA : ∀ i, IsUnit (A i))
    (S : Finset τ) : IsUnit (subKron A S) :=
  kronFamily_isUnit fun i => hA i

omit [Fintype τ] [DecidableEq τ] in
theorem nonempty_subKron_index (hd : ∀ i, 1 ≤ d i) (S : Finset τ) :
    Nonempty (∀ i : S, Fin (d i)) :=
  ⟨fun i => ⟨0, hd i⟩⟩

omit [Fintype τ] in
theorem normExpRank_subKron_union (A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) K) {S T : Finset τ}
    (h : Disjoint S T) (s t : ℝ) :
    normExpRank (subKron A (S ∪ T)) s t = normExpRank (subKron A S ⊗ₖ subKron A T) s t := by
  have h1 := normExpRank_kronFamily_congr (Equiv.Finset.union S T h)
    (fun i : ↥(S ∪ T) => A i) s t
  have h2 := normExpRank_kronFamily_sum
    (fun j : ↥S ⊕ ↥T => A (Equiv.Finset.union S T h j)) s t
  exact h1.symm.trans h2.symm

instance uniqueSingleton (a : τ) : Unique ↥({a} : Finset τ) where
  default := ⟨a, mem_singleton_self a⟩
  uniq i := Subtype.ext (mem_singleton.mp i.2)

omit [Fintype τ] [DecidableEq τ] in
theorem subKron_singleton_submatrix (A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) K) (a : τ) :
    (subKron A {a}).submatrix (Equiv.piUnique fun i : ↥({a} : Finset τ) => Fin (d i)).symm
      (Equiv.piUnique fun i : ↥({a} : Finset τ) => Fin (d i)).symm = A a := by
  ext x y
  simp only [subKron, kronFamily, submatrix_apply, of_apply, Fintype.prod_unique]
  rfl

omit [Fintype τ] in
theorem normExpRank_subKron_insert (A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) K) {a : τ}
    {T : Finset τ} (ha : a ∉ T) (s t : ℝ) :
    normExpRank (subKron A (insert a T)) s t = normExpRank (A a ⊗ₖ subKron A T) s t := by
  rw [Finset.insert_eq, normExpRank_subKron_union A (Finset.disjoint_singleton_left.mpr ha)]
  have h := normExpRank_kronecker_congr_left (subKron A {a})
    (Equiv.piUnique fun i : ↥({a} : Finset τ) => Fin (d i)).symm (subKron A T) s t
  rw [subKron_singleton_submatrix] at h
  exact h.symm

omit [Fintype τ] in
theorem normExpRank_subKron_mono {A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) K}
    (hA : ∀ i, IsUnit (A i)) (hd : ∀ i, 1 ≤ d i) {S S' : Finset τ} (h : S ⊆ S') {s t : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    normExpRank (subKron A S) s t ≤ normExpRank (subKron A S') s t := by
  have e : S' = S ∪ (S' \ S) := (Finset.union_sdiff_of_subset h).symm
  rw [e, normExpRank_subKron_union A Finset.disjoint_sdiff]
  have := nonempty_subKron_index hd (S' \ S)
  exact normExpRank_le_kronecker_left _ (subKron_isUnit hA _) hs0 hs1 ht0 ht1

theorem kronProd_eq_submatrix {k : ℕ} {d : Fin k → ℕ} (A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) K) :
    kronProd A = (kronFamily A).submatrix finPiFinEquiv.symm finPiFinEquiv.symm := by
  ext x y
  rfl

def univPiEquiv (d : τ → ℕ) :
    (∀ i, Fin (d i)) ≃ (∀ i : ↥(univ : Finset τ), Fin (d i)) where
  toFun x i := x i
  invFun y i := y ⟨i, mem_univ i⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [DecidableEq τ] in
theorem subKron_univ_submatrix (A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) K) :
    (subKron A univ).submatrix (univPiEquiv d) (univPiEquiv d) = kronFamily A := by
  ext x y
  exact Finset.prod_coe_sort univ (fun i => A i (x i) (y i))

theorem normExpRank_kronProd {k : ℕ} {d : Fin k → ℕ} (A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) K)
    (s t : ℝ) : normExpRank (kronProd A) s t = normExpRank (subKron A univ) s t := by
  rw [kronProd_eq_submatrix, normExpRank_submatrix, ← subKron_univ_submatrix A,
    normExpRank_submatrix]

end Subproduct

end B0157
