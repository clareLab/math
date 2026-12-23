module

public import B0078.Algebras.Quotient

@[expose] public section

open Module Matrix

namespace B0078.Algebras

noncomputable section

variable {A : Type*} (pr : HomData A) {n k : ℕ}

lemma sub_id_mul {α β γ α' : Type*} [Fintype β] (M : Matrix α β ℂ) (N : Matrix β γ ℂ)
    (e : α' → α) : M.submatrix e id * N = (M * N).submatrix e id := by
  rw [Matrix.submatrix_mul M N e id id Function.bijective_id, Matrix.submatrix_id_id]

lemma mul_sub_id {α β γ γ' : Type*} [Fintype β] (M : Matrix α β ℂ) (N : Matrix β γ ℂ)
    (e : γ' → γ) : M * N.submatrix id e = (M * N).submatrix id e := by
  rw [Matrix.submatrix_mul M N id id e Function.bijective_id, Matrix.submatrix_id_id]

lemma sub_mul_id {α β γ α' γ' : Type*} [Fintype β] (M : Matrix α β ℂ) (N : Matrix β γ ℂ)
    (e : α' → α) (e' : γ' → γ) : M.submatrix e id * N.submatrix id e' = (M * N).submatrix e e' :=
  (Matrix.submatrix_mul M N e id e' Function.bijective_id).symm

section Sum

variable (ρ : A → Matrix (Fin n) (Fin n) ℂ) (τ : A → Matrix (Fin k) (Fin k) ℂ)

abbrev eS : Fin (n + k) ≃ Fin n ⊕ Fin k := finSumFinEquiv.symm

def sumData : HomData.SumData (MatRep.sum ρ τ) ρ τ where
  I₁ := (fromRows (1 : Matrix (Fin n) (Fin n) ℂ) 0).submatrix (eS (n := n) (k := k)) id
  I₂ := (fromRows 0 (1 : Matrix (Fin k) (Fin k) ℂ)).submatrix (eS (n := n) (k := k)) id
  P₁ := (fromCols (1 : Matrix (Fin n) (Fin n) ℂ) 0).submatrix id (eS (n := n) (k := k))
  P₂ := (fromCols 0 (1 : Matrix (Fin k) (Fin k) ℂ)).submatrix id (eS (n := n) (k := k))
  hI₁ a := by
    rw [matRep_sum_eq]
    beta_reduce
    rw [sub_id_mul, Matrix.submatrix_mul_equiv, fromRows_mul, fromBlocks_mul_fromRows]
    simp
  hI₂ a := by
    rw [matRep_sum_eq]
    beta_reduce
    rw [sub_id_mul, Matrix.submatrix_mul_equiv, fromRows_mul, fromBlocks_mul_fromRows]
    simp
  hP₁ a := by
    rw [matRep_sum_eq]
    beta_reduce
    rw [mul_sub_id, Matrix.submatrix_mul_equiv, fromCols_mul_fromBlocks, mul_fromCols]
    simp
  hP₂ a := by
    rw [matRep_sum_eq]
    beta_reduce
    rw [mul_sub_id, Matrix.submatrix_mul_equiv, fromCols_mul_fromBlocks, mul_fromCols]
    simp
  h₁₁ := by
    rw [Matrix.submatrix_mul_equiv, fromCols_mul_fromRows]; simp
  h₂₂ := by
    rw [Matrix.submatrix_mul_equiv, fromCols_mul_fromRows]; simp
  h₁₂ := by
    rw [Matrix.submatrix_mul_equiv, fromCols_mul_fromRows]; simp
  h₂₁ := by
    rw [Matrix.submatrix_mul_equiv, fromCols_mul_fromRows]; simp
  hs := by
    have hadd : ∀ X Y : Matrix (Fin n ⊕ Fin k) (Fin n ⊕ Fin k) ℂ,
        X.submatrix eS eS + Y.submatrix eS eS = (X + Y).submatrix eS eS := fun _ _ => rfl
    rw [sub_mul_id, sub_mul_id, fromRows_mul_fromCols, fromRows_mul_fromCols, hadd, fromBlocks_add]
    simp [Matrix.submatrix_one_equiv]

def isoSum : KMod.Iso (pr.G (MatRep.sum ρ τ)) (KMod.sum (pr.G ρ) (pr.G τ)) :=
  pr.isoSumOf (sumData ρ τ)

end Sum

lemma subsingleton_Gv {m m' : ℕ} (B : A → Matrix (Fin m) (Fin m) ℂ) (h : m' = 0)
    (σ : A → Matrix (Fin m') (Fin m') ℂ) : Subsingleton (pr.Gv B σ) := by
  constructor
  intro x y
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  exact congrArg Submodule.Quotient.mk (Subtype.ext (Matrix.ext fun i =>
    absurd i.isLt (by omega)))

def isoCopies (X : A → Matrix (Fin n) (Fin n) ℂ) : (k : ℕ) →
    KMod.Iso (pr.G (MatRep.copies k X)) (KMod.copies k (pr.G X))
  | 0 =>
    haveI : Subsingleton (pr.G (MatRep.copies 0 X)).V₀ :=
      subsingleton_Gv pr pr.B₀ (Nat.mul_zero n) _
    haveI : Subsingleton (pr.G (MatRep.copies 0 X)).V₁ :=
      subsingleton_Gv pr pr.B₁ (Nat.mul_zero n) _
    show KMod.Iso (pr.G (MatRep.copies 0 X)) KMod.zero from
    { e₀ := LinearEquiv.ofSubsingleton _ _
      e₁ := LinearEquiv.ofSubsingleton _ _
      comm := fun _ => LinearMap.ext fun _ => Subsingleton.elim _ _ }
  | k + 1 => (isoSum pr _ X).trans ((isoCopies X k).sumCongr (KMod.Iso.refl _))

end

end B0078.Algebras
