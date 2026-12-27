module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import B0078.Statements.Main

@[expose] public section

open Module Matrix

namespace B0078.Algebras

noncomputable section

variable {A : Type*}
variable {ι κ ν ι' κ' : Type*} [Fintype ι] [Fintype κ] [Fintype ν] [Fintype ι'] [Fintype κ']

def AHom (ρ : A → Matrix ι ι ℂ) (σ : A → Matrix κ κ ℂ) : Submodule ℂ (Matrix κ ι ℂ) where
  carrier := {f | ∀ a, f * ρ a = σ a * f}
  add_mem' {f g} hf hg a := by
    change (f + g) * ρ a = σ a * (f + g); rw [Matrix.add_mul, Matrix.mul_add, hf a, hg a]
  zero_mem' a := by simp
  smul_mem' r f hf a := by
    change (r • f) * ρ a = σ a * (r • f); rw [Matrix.smul_mul, Matrix.mul_smul, hf a]

lemma hom_eq_AHom {n m : ℕ} (ρ : A → Matrix (Fin n) (Fin n) ℂ)
    (σ : A → Matrix (Fin m) (Fin m) ℂ) : MatRep.Hom ρ σ = AHom ρ σ := rfl

lemma AHom.mul_mem {ρ : A → Matrix ι ι ℂ} {σ : A → Matrix κ κ ℂ} {τ : A → Matrix ν ν ℂ}
    {f : Matrix ν κ ℂ} {g : Matrix κ ι ℂ} (hf : f ∈ AHom σ τ) (hg : g ∈ AHom ρ σ) :
    f * g ∈ AHom ρ τ := fun a => by
  rw [Matrix.mul_assoc, hg a, ← Matrix.mul_assoc, hf a, Matrix.mul_assoc]

section Iso

variable [DecidableEq κ] [DecidableEq κ'] {ρ : A → Matrix ι ι ℂ}
  {σ : A → Matrix κ κ ℂ} {σ' : A → Matrix κ' κ' ℂ}
  {T : Matrix κ' κ ℂ} {T' : Matrix κ κ' ℂ}

def homIsoRight (ρ : A → Matrix ι ι ℂ) (hT : T ∈ AHom σ σ') (hT' : T' ∈ AHom σ' σ)
    (h₁ : T' * T = 1) (h₂ : T * T' = 1) : AHom ρ σ ≃ₗ[ℂ] AHom ρ σ' where
  toFun f := ⟨T * f.1, AHom.mul_mem hT f.2⟩
  invFun f := ⟨T' * f.1, AHom.mul_mem hT' f.2⟩
  map_add' f g := Subtype.ext (Matrix.mul_add _ _ _)
  map_smul' r f := Subtype.ext (Matrix.mul_smul _ _ _)
  left_inv f := Subtype.ext (by simp only [← Matrix.mul_assoc, h₁, Matrix.one_mul])
  right_inv f := Subtype.ext (by simp only [← Matrix.mul_assoc, h₂, Matrix.one_mul])

end Iso

section Conj

variable {n : ℕ}

lemma conj_mem (g : GL (Fin n) ℂ) (σ : A → Matrix (Fin n) (Fin n) ℂ) :
    (g : Matrix (Fin n) (Fin n) ℂ) ∈ AHom σ (MatRep.conj g σ) := fun a => by
  simp only [MatRep.conj, Matrix.mul_assoc]
  rw [Units.inv_mul, Matrix.mul_one]

lemma conj_inv_mem (g : GL (Fin n) ℂ) (σ : A → Matrix (Fin n) (Fin n) ℂ) :
    ((g⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) ∈
      AHom (MatRep.conj g σ) σ := fun a => by
  simp only [MatRep.conj, ← Matrix.mul_assoc]
  rw [Units.inv_mul, Matrix.one_mul]

def homConjRight (ρ : A → Matrix ι ι ℂ) (g : GL (Fin n) ℂ) (σ : A → Matrix (Fin n) (Fin n) ℂ) :
    AHom ρ σ ≃ₗ[ℂ] AHom ρ (MatRep.conj g σ) :=
  homIsoRight ρ (conj_mem g σ) (conj_inv_mem g σ) (Units.inv_mul g) (Units.mul_inv g)

end Conj

section Reindex

omit [Fintype ι] in
lemma sub_mul_sub (X : Matrix κ κ ℂ) (f : Matrix κ' ι ℂ) (e : κ' ≃ κ) :
    ((X.submatrix e e) * f).submatrix e.symm id = X * f.submatrix e.symm id := by
  rw [Matrix.submatrix_mul _ _ _ e.symm _ e.symm.bijective]
  simp [Matrix.submatrix_submatrix]

omit [Fintype κ] in
lemma mul_sub_sub (f : Matrix κ ι' ℂ) (X : Matrix ι ι ℂ) (e : ι' ≃ ι) :
    (f * X.submatrix e e).submatrix id e.symm = f.submatrix id e.symm * X := by
  rw [Matrix.submatrix_mul _ _ _ e.symm _ e.symm.bijective]
  simp [Matrix.submatrix_submatrix]

def homReindexRight (ρ : A → Matrix ι ι ℂ) (σ : A → Matrix κ κ ℂ) (e : κ' ≃ κ) :
    AHom ρ (fun a => (σ a).submatrix e e) ≃ₗ[ℂ] AHom ρ σ where
  toFun f := ⟨f.1.submatrix e.symm id, fun a => by
    have h := congrArg (fun M => M.submatrix e.symm id) (f.2 a)
    simp only [sub_mul_sub] at h
    rw [← h, Matrix.submatrix_mul _ _ _ id _ Function.bijective_id]
    simp⟩
  invFun f := ⟨f.1.submatrix e id, fun a => by
    show f.1.submatrix e id * ρ a = (σ a).submatrix e e * f.1.submatrix e id
    rw [Matrix.submatrix_mul_equiv (σ a) f.1 e e id, ← f.2 a,
      Matrix.submatrix_mul f.1 (ρ a) e id id Function.bijective_id, Matrix.submatrix_id_id]⟩
  map_add' f g := rfl
  map_smul' r f := rfl
  left_inv f := Subtype.ext (by simp [Matrix.submatrix_submatrix])
  right_inv f := Subtype.ext (by simp [Matrix.submatrix_submatrix])

def homReindexLeft (ρ : A → Matrix ι ι ℂ) (σ : A → Matrix κ κ ℂ) (e : ι' ≃ ι) :
    AHom (fun a => (ρ a).submatrix e e) σ ≃ₗ[ℂ] AHom ρ σ where
  toFun f := ⟨f.1.submatrix id e.symm, fun a => by
    have h := congrArg (fun M => M.submatrix id e.symm) (f.2 a)
    simp only [mul_sub_sub] at h
    rw [h, Matrix.submatrix_mul _ _ _ id _ Function.bijective_id]
    simp⟩
  invFun f := ⟨f.1.submatrix id e, fun a => by
    show f.1.submatrix id e * (ρ a).submatrix e e = σ a * f.1.submatrix id e
    rw [Matrix.submatrix_mul_equiv f.1 (ρ a) id e e, f.2 a,
      Matrix.submatrix_mul (σ a) f.1 id id e Function.bijective_id, Matrix.submatrix_id_id]⟩
  map_add' f g := rfl
  map_smul' r f := rfl
  left_inv f := Subtype.ext (by simp [Matrix.submatrix_submatrix])
  right_inv f := Subtype.ext (by simp [Matrix.submatrix_submatrix])

end Reindex

def homTranspose (ρ : A → Matrix ι ι ℂ) (σ : A → Matrix κ κ ℂ) :
    AHom ρ σ ≃ₗ[ℂ] AHom (fun a => (σ a)ᵀ) (fun a => (ρ a)ᵀ) where
  toFun f := ⟨f.1ᵀ, fun a => by
    rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, f.2 a]⟩
  invFun f := ⟨f.1ᵀ, fun a => by
    have h := congrArg Matrix.transpose (f.2 a)
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose] at h
    exact h.symm⟩
  map_add' f g := rfl
  map_smul' r f := rfl
  left_inv f := Subtype.ext (Matrix.transpose_transpose _)
  right_inv f := Subtype.ext (Matrix.transpose_transpose _)

section Blocks

lemma fromRows_mem_iff (X : Matrix ι ι ℂ) (S : Matrix κ κ ℂ) (S' : Matrix κ' κ' ℂ)
    (g₁ : Matrix κ ι ℂ) (g₂ : Matrix κ' ι ℂ) :
    fromRows g₁ g₂ * X = fromBlocks S 0 0 S' * fromRows g₁ g₂ ↔
      g₁ * X = S * g₁ ∧ g₂ * X = S' * g₂ := by
  rw [fromRows_mul, fromBlocks_mul_fromRows, fromRows_ext_iff]
  simp

def homBlockRight (ρ : A → Matrix ι ι ℂ) (σ : A → Matrix κ κ ℂ) (τ : A → Matrix κ' κ' ℂ) :
    AHom ρ (fun a => fromBlocks (σ a) 0 0 (τ a)) ≃ₗ[ℂ] AHom ρ σ × AHom ρ τ where
  toFun f := (⟨f.1.toRows₁, fun a => by
      have h := f.2 a
      rw [← fromRows_toRows f.1] at h
      exact ((fromRows_mem_iff _ _ _ _ _).1 h).1⟩,
    ⟨f.1.toRows₂, fun a => by
      have h := f.2 a
      rw [← fromRows_toRows f.1] at h
      exact ((fromRows_mem_iff _ _ _ _ _).1 h).2⟩)
  invFun g := ⟨fromRows g.1.1 g.2.1, fun a => (fromRows_mem_iff _ _ _ _ _).2 ⟨g.1.2 a, g.2.2 a⟩⟩
  map_add' f g := by ext <;> rfl
  map_smul' r f := by ext <;> rfl
  left_inv f := Subtype.ext (fromRows_toRows f.1)
  right_inv g := by ext <;> rfl

end Blocks

section Fin

variable {n m : ℕ}

lemma matRep_sum_eq (ρ : A → Matrix (Fin n) (Fin n) ℂ) (σ : A → Matrix (Fin m) (Fin m) ℂ) :
    MatRep.sum ρ σ =
      fun a => (fromBlocks (ρ a) 0 0 (σ a)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm :=
  rfl

lemma finrank_hom_sum_right (ρ : A → Matrix ι ι ℂ) (σ : A → Matrix (Fin n) (Fin n) ℂ)
    (τ : A → Matrix (Fin m) (Fin m) ℂ) :
    finrank ℂ (AHom ρ (MatRep.sum σ τ)) =
      finrank ℂ (AHom ρ σ) + finrank ℂ (AHom ρ τ) := by
  rw [matRep_sum_eq,
    (homReindexRight ρ (fun a => fromBlocks (σ a) 0 0 (τ a)) finSumFinEquiv.symm).finrank_eq,
    (homBlockRight ρ σ τ).finrank_eq, finrank_prod]

lemma finrank_hom_zero_right (ρ : A → Matrix ι ι ℂ) (σ : A → Matrix (Fin 0) (Fin 0) ℂ) :
    finrank ℂ (AHom ρ σ) = 0 := by
  have : Subsingleton (AHom ρ σ) :=
    ⟨fun f g => Subtype.ext (Matrix.ext fun i => Fin.elim0 i)⟩
  exact finrank_zero_of_subsingleton

lemma finrank_hom_copies_right (ρ : A → Matrix ι ι ℂ) (σ : A → Matrix (Fin n) (Fin n) ℂ) :
    ∀ k, finrank ℂ (AHom ρ (MatRep.copies k σ)) = k * finrank ℂ (AHom ρ σ)
  | 0 => by rw [zero_mul]; exact finrank_hom_zero_right ρ _
  | k + 1 => by
    show finrank ℂ (AHom ρ (MatRep.sum (MatRep.copies k σ) σ)) = _
    rw [finrank_hom_sum_right, finrank_hom_copies_right ρ σ k]
    ring

end Fin

end

end B0078.Algebras
