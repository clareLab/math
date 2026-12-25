module

public import B0110.Reality

@[expose] public section

namespace B0110

open Matrix B0042 B0042.Statements Statements
open scoped ComplexOrder

noncomputable section

section KroneckerProduct

variable {κ : Type} [Fintype κ] [DecidableEq κ] {d : κ → ℕ}

def kroneckerProduct (A : (i : κ) → Matrix (Fin (d i)) (Fin (d i)) ℂ) :
    Matrix (Idx d) (Idx d) ℂ :=
  fun x y => ∏ i, A i (x i) (y i)

theorem kroneckerProduct_mul (A B : (i : κ) → Matrix (Fin (d i)) (Fin (d i)) ℂ) :
    kroneckerProduct A * kroneckerProduct B = kroneckerProduct fun i => A i * B i := by
  ext x z
  simp only [Matrix.mul_apply, kroneckerProduct, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun i k => A i (x i) k * B i k (z i)).symm

theorem trace_kroneckerProduct (A : (i : κ) → Matrix (Fin (d i)) (Fin (d i)) ℂ) :
    (kroneckerProduct A).trace = ∏ i, (A i).trace := by
  simp only [Matrix.trace, diag_apply, kroneckerProduct]
  exact (Fintype.prod_sum fun i k => A i k k).symm

omit [DecidableEq κ] in
theorem conjTranspose_kroneckerProduct (A : (i : κ) → Matrix (Fin (d i)) (Fin (d i)) ℂ) :
    (kroneckerProduct A)ᴴ = kroneckerProduct fun i => (A i)ᴴ := by
  ext x y
  simp only [conjTranspose_apply, kroneckerProduct, star_prod]

omit [DecidableEq κ] in
theorem kroneckerProduct_one :
    kroneckerProduct (fun i => (1 : Matrix (Fin (d i)) (Fin (d i)) ℂ)) = 1 := by
  ext x y
  by_cases h : x = y
  · subst h
    simp [kroneckerProduct]
  · rw [one_apply_ne h]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

omit [DecidableEq κ] in
theorem isHermitian_kroneckerProduct {A : (i : κ) → Matrix (Fin (d i)) (Fin (d i)) ℂ}
    (hA : ∀ i, (A i).IsHermitian) : (kroneckerProduct A).IsHermitian := by
  unfold IsHermitian
  rw [conjTranspose_kroneckerProduct]
  exact congrArg kroneckerProduct (funext fun i => (hA i).eq)

theorem kroneckerProduct_apply_join (S : Finset κ)
    (A : (i : κ) → Matrix (Fin (d i)) (Fin (d i)) ℂ) (u u' : IdxIn d S) (v v' : IdxOut d S) :
    kroneckerProduct A (join S u v) (join S u' v') =
      (∏ i : {i // i ∈ S}, A i.1 (u i) (u' i)) * ∏ i : {i // i ∉ S}, A i.1 (v i) (v' i) := by
  unfold kroneckerProduct
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ S)]
  congr 1
  · refine Finset.prod_congr (by ext; simp) fun i _ => ?_
    simp [join, i.2]
  · refine Finset.prod_congr (by ext; simp) fun i _ => ?_
    simp [join, i.2]

theorem reducedMatrix_kroneckerProduct (S : Finset κ)
    (A : (i : κ) → Matrix (Fin (d i)) (Fin (d i)) ℂ) :
    reducedMatrix S (kroneckerProduct A) =
      (∏ i : {i // i ∉ S}, (A i.1).trace) •
        (kroneckerProduct (d := fun i : {i // i ∈ S} => d i.1) fun i => A i.1 :
          Matrix (IdxIn d S) (IdxIn d S) ℂ) := by
  ext u u'
  simp only [reducedMatrix, kroneckerProduct_apply_join, Matrix.smul_apply, smul_eq_mul]
  rw [← Finset.mul_sum]
  have h : ∑ v : IdxOut d S, ∏ i : {i // i ∉ S}, A i.1 (v i) (v i) =
      ∏ i : {i // i ∉ S}, (A i.1).trace := by
    simp only [Matrix.trace, diag_apply]
    exact (Fintype.prod_sum fun (i : {i // i ∉ S}) k => A i.1 k k).symm
  rw [h, mul_comm]
  rfl

theorem tensorOne_kroneckerProduct (S : Finset κ)
    (A : (i : κ) → Matrix (Fin (d i)) (Fin (d i)) ℂ) (hA : ∀ i, i ∉ S → A i = 1) :
    tensorOne S (kroneckerProduct (d := fun i : {i // i ∈ S} => d i.1) fun i => A i.1 :
        Matrix (IdxIn d S) (IdxIn d S) ℂ) = kroneckerProduct A := by
  ext x y
  have hx : x = join S (projIn S x) (projOut S x) := by
    funext i
    by_cases h : i ∈ S <;> simp [join, projIn, projOut, h]
  have hy : y = join S (projIn S y) (projOut S y) := by
    funext i
    by_cases h : i ∈ S <;> simp [join, projIn, projOut, h]
  have hout : ∏ i : {i // i ∉ S}, A i.1 (projOut S x i) (projOut S y i) =
      if projOut S x = projOut S y then 1 else 0 := by
    by_cases h : projOut S x = projOut S y
    · rw [ite_eq_left h]
      exact Finset.prod_eq_one fun i _ => by rw [hA i.1 i.2, h, one_apply_eq]
    · rw [ite_eq_right h]
      obtain ⟨i, hi⟩ := Function.ne_iff.1 h
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hA i.1 i.2, one_apply_ne hi])
  conv_rhs => rw [hx, hy, kroneckerProduct_apply_join, hout]
  simp only [tensorOne, kroneckerProduct]
  split_ifs <;> simp

theorem reducedMatrix_add (S : Finset κ) (ρ σ : Matrix (Idx d) (Idx d) ℂ) :
    reducedMatrix S (ρ + σ) = reducedMatrix S ρ + reducedMatrix S σ := by
  ext u u'
  simp only [reducedMatrix, Matrix.add_apply, Finset.sum_add_distrib]

theorem reducedMatrix_smul (S : Finset κ) (c : ℂ) (ρ : Matrix (Idx d) (Idx d) ℂ) :
    reducedMatrix S (c • ρ) = c • reducedMatrix S ρ := by
  ext u u'
  simp only [reducedMatrix, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]

theorem tensorOne_add (S : Finset κ) (A B : Matrix (IdxIn d S) (IdxIn d S) ℂ) :
    tensorOne S (A + B) = tensorOne S A + tensorOne S B := by
  ext x y
  simp only [tensorOne, Matrix.add_apply]
  split_ifs <;> simp

theorem tensorOne_smul (S : Finset κ) (c : ℂ) (A : Matrix (IdxIn d S) (IdxIn d S) ℂ) :
    tensorOne S (c • A) = c • tensorOne S A := by
  ext x y
  simp only [tensorOne, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem tensorOne_one (S : Finset κ) :
    tensorOne S (1 : Matrix (IdxIn d S) (IdxIn d S) ℂ) = 1 := by
  have h := tensorOne_kroneckerProduct S (fun i => (1 : Matrix (Fin (d i)) (Fin (d i)) ℂ))
    fun _ _ => rfl
  simp only [kroneckerProduct_one] at h
  exact h

theorem tensorOne_sub (S : Finset κ) (A B : Matrix (IdxIn d S) (IdxIn d S) ℂ) :
    tensorOne S (A - B) = tensorOne S A - tensorOne S B := by
  ext x y
  simp only [tensorOne, Matrix.sub_apply]
  split_ifs <;> simp

def kroneckerProductIn (S : Finset κ) (A : (i : κ) → Matrix (Fin (d i)) (Fin (d i)) ℂ) :
    Matrix (IdxIn d S) (IdxIn d S) ℂ :=
  kroneckerProduct (d := fun i : {i // i ∈ S} => d i.1) fun i => A i.1

omit [Fintype κ] in
theorem kroneckerProductIn_mul (S : Finset κ) (A B : (i : κ) → Matrix (Fin (d i)) (Fin (d i)) ℂ) :
    kroneckerProductIn S A * kroneckerProductIn S B = kroneckerProductIn S fun i => A i * B i :=
  kroneckerProduct_mul (d := fun i : {i // i ∈ S} => d i.1) _ _

omit [Fintype κ] [DecidableEq κ] in
theorem isHermitian_kroneckerProductIn (S : Finset κ)
    {A : (i : κ) → Matrix (Fin (d i)) (Fin (d i)) ℂ} (hA : ∀ i, (A i).IsHermitian) :
    (kroneckerProductIn S A).IsHermitian :=
  isHermitian_kroneckerProduct (d := fun i : {i // i ∈ S} => d i.1) fun i => hA i.1

omit [Fintype κ] [DecidableEq κ] in
theorem kroneckerProductIn_one (S : Finset κ) :
    kroneckerProductIn S (fun i => (1 : Matrix (Fin (d i)) (Fin (d i)) ℂ)) = 1 :=
  kroneckerProduct_one (d := fun i : {i // i ∈ S} => d i.1)

theorem reducedMatrix_kroneckerProduct_of_eq_one (S : Finset κ)
    (A : (i : κ) → Matrix (Fin (d i)) (Fin (d i)) ℂ) (hA : ∀ i, i ∉ S → A i = 1) :
    reducedMatrix S (kroneckerProduct A) =
      (∏ i : {i // i ∉ S}, (d i.1 : ℂ)) • kroneckerProductIn S A := by
  rw [reducedMatrix_kroneckerProduct]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [hA i.1 i.2, trace_one, Fintype.card_fin]

theorem reducedMatrix_kroneckerProduct_of_trace_eq_zero (S : Finset κ)
    (A : (i : κ) → Matrix (Fin (d i)) (Fin (d i)) ℂ) {j : κ} (hj : j ∉ S)
    (h : (A j).trace = 0) : reducedMatrix S (kroneckerProduct A) = 0 := by
  rw [reducedMatrix_kroneckerProduct, Finset.prod_eq_zero (Finset.mem_univ ⟨j, hj⟩) h, zero_smul]

theorem tensorOne_kroneckerProductIn (S : Finset κ)
    (A : (i : κ) → Matrix (Fin (d i)) (Fin (d i)) ℂ) (hA : ∀ i, i ∉ S → A i = 1) :
    tensorOne S (kroneckerProductIn S A) = kroneckerProduct A :=
  tensorOne_kroneckerProduct S A hA

theorem reducedMatrix_one (S : Finset κ) :
    reducedMatrix S (1 : Matrix (Idx d) (Idx d) ℂ) =
      (∏ i : {i // i ∉ S}, (d i.1 : ℂ)) • (1 : Matrix (IdxIn d S) (IdxIn d S) ℂ) := by
  rw [← kroneckerProduct_one, reducedMatrix_kroneckerProduct_of_eq_one S _ fun _ _ => rfl,
    kroneckerProductIn_one]

end KroneckerProduct

end

end B0110
