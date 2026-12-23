module

public import B0078.Algebras.Functor
public import B0078.Catalyst.Chain

@[expose] public section

open Module Matrix

namespace B0078.Algebras

noncomputable section

variable {κ : Type}

def contract {r d : ℕ} (F : Matrix κ (Fin r × Fin d) ℂ) (v : Fin d → ℂ) : Matrix κ (Fin r) ℂ :=
  Matrix.of fun k i => ∑ s, F k (i, s) * v s

section Contract

variable {r r' d d' : ℕ}

lemma contract_add_right (F : Matrix κ (Fin r × Fin d) ℂ) (v w : Fin d → ℂ) :
    contract F (v + w) = contract F v + contract F w := by
  ext k i; simp [contract, mul_add, Finset.sum_add_distrib]

lemma contract_smul_right (F : Matrix κ (Fin r × Fin d) ℂ) (c : ℂ) (v : Fin d → ℂ) :
    contract F (c • v) = c • contract F v := by
  ext k i
  simp only [contract, of_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma contract_add_left (F G : Matrix κ (Fin r × Fin d) ℂ) (v : Fin d → ℂ) :
    contract (F + G) v = contract F v + contract G v := by
  ext k i; simp [contract, add_mul, Finset.sum_add_distrib]

lemma contract_smul_left (c : ℂ) (F : Matrix κ (Fin r × Fin d) ℂ) (v : Fin d → ℂ) :
    contract (c • F) v = c • contract F v := by
  ext k i
  simp only [contract, of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma contract_sum_left {ι : Type*} (s : Finset ι) (F : ι → Matrix κ (Fin r × Fin d) ℂ)
    (v : Fin d → ℂ) : contract (∑ i ∈ s, F i) v = ∑ i ∈ s, contract (F i) v := by
  ext k x
  simp only [contract, of_apply, Matrix.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

lemma contract_mul_left [Fintype κ] {ν : Type} (X : Matrix ν κ ℂ)
    (F : Matrix κ (Fin r × Fin d) ℂ) (v : Fin d → ℂ) : contract (X * F) v = X * contract F v := by
  ext k i
  simp only [contract, Matrix.mul_apply, of_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma contract_mul_kron (F : Matrix κ (Fin r × Fin d) ℂ) (Y : Matrix (Fin r) (Fin r') ℂ)
    (U : Matrix (Fin d) (Fin d') ℂ) (v : Fin d' → ℂ) :
    contract (F * kroneckerMap (fun x y : ℂ => x * y) Y U) v = contract F (U *ᵥ v) * Y := by
  ext k i
  simp only [contract, Matrix.mul_apply, of_apply, kroneckerMap_apply, Fintype.sum_prod_type,
    mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i' _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma contract_one_kron (F : Matrix κ (Fin r × Fin d) ℂ) (Y : Matrix (Fin r) (Fin r') ℂ)
    (v : Fin d → ℂ) :
    contract (F * kroneckerMap (fun x y : ℂ => x * y) Y (1 : Matrix (Fin d) (Fin d) ℂ)) v =
      contract F v * Y := by
  rw [contract_mul_kron, Matrix.one_mulVec]

lemma contract_ext {F G : Matrix κ (Fin r × Fin d) ℂ} (h : ∀ v, contract F v = contract G v) :
    F = G := by
  ext k ⟨i, s⟩
  have := congrArg (fun M => M k i) (h (Pi.single s 1))
  simpa [contract, Pi.single_apply] using this

def uncontract (φ : (Fin d → ℂ) →ₗ[ℂ] Matrix κ (Fin r) ℂ) : Matrix κ (Fin r × Fin d) ℂ :=
  Matrix.of fun k x => φ (fun j => if x.2 = j then 1 else 0) k x.1

lemma contract_uncontract (φ : (Fin d → ℂ) →ₗ[ℂ] Matrix κ (Fin r) ℂ) (v : Fin d → ℂ) :
    contract (uncontract φ) v = φ v := by
  ext k i
  conv_rhs => rw [pi_eq_sum_univ v]
  simp only [contract, uncontract, of_apply, map_sum, map_smul, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end Contract

def Rep.trHom {d₀ d₁ e₀ e₁ : ℕ} (X : Rep ℂ d₀ d₁) (Y : Rep ℂ e₀ e₁) :
    B0078.Rep.Hom X Y ≃ₗ[ℂ] B0078.Rep.Hom (Rep.tr Y) (Rep.tr X) where
  toFun g := ⟨(g.1.2ᵀ, g.1.1ᵀ), fun j => by
    show g.1.1ᵀ * (Y j)ᵀ = (X j)ᵀ * g.1.2ᵀ
    rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, g.2 j]⟩
  invFun g := ⟨(g.1.2ᵀ, g.1.1ᵀ), fun j => by
    have h := congrArg Matrix.transpose (g.2 j)
    simp only [Rep.tr, Matrix.transpose_mul, Matrix.transpose_transpose] at h
    exact h.symm⟩
  map_add' f g := rfl
  map_smul' c f := rfl
  left_inv g := by ext <;> simp
  right_inv g := by ext <;> simp

lemma Rep.tr_tr {d₀ d₁ : ℕ} (U : Rep ℂ d₀ d₁) : Rep.tr (Rep.tr U) = U :=
  funext fun _ => Matrix.transpose_transpose _

namespace Tri

variable [Fintype κ] {A : Type*} (T : Tri A) (S : A → Matrix κ κ ℂ) {d₀ d₁ : ℕ}

def W₀ : Submodule ℂ (Matrix κ (Fin T.p) ℂ × (Fin 3 → Matrix κ (Fin T.q) ℂ)) where
  carrier := {x | (∀ j, x.2 j ∈ AHom T.Q S) ∧
    ∀ a, x.1 * T.P a + ∑ j, x.2 j * T.R j a = S a * x.1}
  add_mem' {x y} hx hy := ⟨fun j => (AHom T.Q S).add_mem (hx.1 j) (hy.1 j), fun a => by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Matrix.add_mul, Finset.sum_add_distrib,
      Matrix.mul_add]
    rw [← hx.2 a, ← hy.2 a]; abel⟩
  zero_mem' := ⟨fun j => (AHom T.Q S).zero_mem, fun a => by simp⟩
  smul_mem' c x hx := ⟨fun j => (AHom T.Q S).smul_mem c (hx.1 j), fun a => by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Matrix.smul_mul, ← Finset.smul_sum,
      Matrix.mul_smul, ← smul_add]
    rw [hx.2 a]⟩

def FR : KMod where
  V₀ := T.W₀ S
  V₁ := AHom T.Q S
  arr j :=
    { toFun := fun x => ⟨x.1.2 j, x.2.1 j⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

lemma mem_blk_iff (U : Rep ℂ d₀ d₁) (f₀ : Matrix κ (Fin T.p × Fin d₀) ℂ)
    (f₁ : Matrix κ (Fin T.q × Fin d₁) ℂ) (a : A) :
    fromCols f₀ f₁ * T.blk U a = S a * fromCols f₀ f₁ ↔
      f₀ * kroneckerMap (fun x y : ℂ => x * y) (T.P a) (1 : Matrix (Fin d₀) (Fin d₀) ℂ) +
          f₁ * ∑ j, kroneckerMap (fun x y : ℂ => x * y) (T.R j a) (U j) = S a * f₀ ∧
        f₁ * kroneckerMap (fun x y : ℂ => x * y) (T.Q a) (1 : Matrix (Fin d₁) (Fin d₁) ℂ) =
          S a * f₁ := by
  rw [blk, fromCols_mul_fromBlocks, mul_fromCols, fromCols_ext_iff]
  simp

variable {S} {U : Rep ℂ d₀ d₁}

lemma blk_parts (f : AHom (T.blk U) S) (a : A) :
    f.1.toCols₁ * kroneckerMap (fun x y : ℂ => x * y) (T.P a) (1 : Matrix (Fin d₀) (Fin d₀) ℂ) +
        f.1.toCols₂ * ∑ j, kroneckerMap (fun x y : ℂ => x * y) (T.R j a) (U j) = S a * f.1.toCols₁ ∧
      f.1.toCols₂ * kroneckerMap (fun x y : ℂ => x * y) (T.Q a) (1 : Matrix (Fin d₁) (Fin d₁) ℂ) =
        S a * f.1.toCols₂ := by
  have h := f.2 a
  rw [← fromCols_toCols f.1] at h
  exact (T.mem_blk_iff S U _ _ a).1 h

lemma contract₁_mem (f : AHom (T.blk U) S) (w : Fin d₁ → ℂ) :
    contract f.1.toCols₂ w ∈ AHom T.Q S := fun a => by
  rw [← contract_one_kron, (T.blk_parts f a).2, contract_mul_left]

lemma contract₀_mem (f : AHom (T.blk U) S) (v : Fin d₀ → ℂ) :
    (contract f.1.toCols₁ v, fun j => contract f.1.toCols₂ (U j *ᵥ v)) ∈ T.W₀ S := by
  refine ⟨fun j => T.contract₁_mem f _, fun a => ?_⟩
  have h := congrArg (fun F => contract F v) (T.blk_parts f a).1
  rw [contract_add_left, contract_one_kron, Matrix.mul_sum, contract_sum_left,
    contract_mul_left] at h
  simpa only [contract_mul_kron] using h

def lin₀ (f : AHom (T.blk U) S) : (Fin d₀ → ℂ) →ₗ[ℂ] T.W₀ S where
  toFun v := ⟨_, T.contract₀_mem f v⟩
  map_add' v w := Subtype.ext (Prod.ext (contract_add_right _ _ _)
    (funext fun j => by simp only [Matrix.mulVec_add, contract_add_right]; rfl))
  map_smul' c v := Subtype.ext (Prod.ext (contract_smul_right _ _ _)
    (funext fun j => by simp only [Matrix.mulVec_smul, contract_smul_right]; rfl))

def lin₁ (f : AHom (T.blk U) S) : (Fin d₁ → ℂ) →ₗ[ℂ] AHom T.Q S where
  toFun w := ⟨_, T.contract₁_mem f w⟩
  map_add' _ _ := Subtype.ext (contract_add_right _ _ _)
  map_smul' _ _ := Subtype.ext (contract_smul_right _ _ _)

def toPair (f : AHom (T.blk U) S) : KMod.homSpace (Rep.toKMod U) (T.FR S) :=
  ⟨(T.lin₀ f, T.lin₁ f), fun _ => LinearMap.ext fun _ => rfl⟩

def part₀ (g : KMod.homSpace (Rep.toKMod U) (T.FR S)) :
    (Fin d₀ → ℂ) →ₗ[ℂ] Matrix κ (Fin T.p) ℂ :=
  (LinearMap.fst ℂ _ _ ∘ₗ (T.W₀ S).subtype) ∘ₗ g.1.1

def part₁ (g : KMod.homSpace (Rep.toKMod U) (T.FR S)) :
    (Fin d₁ → ℂ) →ₗ[ℂ] Matrix κ (Fin T.q) ℂ :=
  (AHom T.Q S).subtype ∘ₗ g.1.2

lemma part_comm (g : KMod.homSpace (Rep.toKMod U) (T.FR S)) (j : Fin 3) (v : Fin d₀ → ℂ) :
    T.part₁ g (U j *ᵥ v) = (g.1.1 v).1.2 j := by
  have h := congrArg (fun φ => (φ v).1) (g.2 j)
  exact h

def ofPair (g : KMod.homSpace (Rep.toKMod U) (T.FR S)) : AHom (T.blk U) S :=
  ⟨fromCols (uncontract (T.part₀ g)) (uncontract (T.part₁ g)), fun a => by
    refine (T.mem_blk_iff S U _ _ a).2 ⟨contract_ext fun v => ?_, contract_ext fun v => ?_⟩
    · rw [contract_add_left, contract_one_kron, Matrix.mul_sum, contract_sum_left,
        contract_mul_left]
      simp only [contract_mul_kron, contract_uncontract, T.part_comm g]
      exact (g.1.1 v).2.2 a
    · rw [contract_one_kron, contract_mul_left, contract_uncontract]
      exact (g.1.2 v).2 a⟩

def homEquivFR (U : Rep ℂ d₀ d₁) :
    AHom (T.blk U) S ≃ₗ[ℂ] KMod.homSpace (Rep.toKMod U) (T.FR S) where
  toFun := T.toPair
  invFun := T.ofPair
  map_add' f g := by
    have h₁ : (f + g).1.toCols₁ = f.1.toCols₁ + g.1.toCols₁ := rfl
    have h₂ : (f + g).1.toCols₂ = f.1.toCols₂ + g.1.toCols₂ := rfl
    refine Subtype.ext (Prod.ext
      (LinearMap.ext fun v => Subtype.ext (Prod.ext ?_ (funext fun j => ?_)))
      (LinearMap.ext fun w => Subtype.ext ?_))
    · show contract (f + g).1.toCols₁ v = contract f.1.toCols₁ v + contract g.1.toCols₁ v
      rw [h₁, contract_add_left]
    · show contract (f + g).1.toCols₂ (U j *ᵥ v) =
        contract f.1.toCols₂ (U j *ᵥ v) + contract g.1.toCols₂ (U j *ᵥ v)
      rw [h₂, contract_add_left]
    · show contract (f + g).1.toCols₂ w = contract f.1.toCols₂ w + contract g.1.toCols₂ w
      rw [h₂, contract_add_left]
  map_smul' c f := by
    have h₁ : (c • f).1.toCols₁ = c • f.1.toCols₁ := rfl
    have h₂ : (c • f).1.toCols₂ = c • f.1.toCols₂ := rfl
    refine Subtype.ext (Prod.ext
      (LinearMap.ext fun v => Subtype.ext (Prod.ext ?_ (funext fun j => ?_)))
      (LinearMap.ext fun w => Subtype.ext ?_))
    · show contract (c • f).1.toCols₁ v = c • contract f.1.toCols₁ v
      rw [h₁, contract_smul_left]
    · show contract (c • f).1.toCols₂ (U j *ᵥ v) = c • contract f.1.toCols₂ (U j *ᵥ v)
      rw [h₂, contract_smul_left]
    · show contract (c • f).1.toCols₂ w = c • contract f.1.toCols₂ w
      rw [h₂, contract_smul_left]
  left_inv f := by
    refine Subtype.ext ?_
    conv_rhs => rw [← fromCols_toCols f.1]
    refine (fromCols_ext_iff _ _ _ _).2 ⟨contract_ext fun v => ?_, contract_ext fun v => ?_⟩
    · rw [contract_uncontract]; rfl
    · rw [contract_uncontract]; rfl
  right_inv g := by
    refine Subtype.ext (Prod.ext (LinearMap.ext fun v => ?_) (LinearMap.ext fun w => ?_))
    · refine Subtype.ext (Prod.ext ?_ (funext fun j => ?_))
      · exact contract_uncontract (T.part₀ g) v
      · exact (contract_uncontract (T.part₁ g) _).trans (T.part_comm g j v)
    · exact Subtype.ext (contract_uncontract (T.part₁ g) w)

variable (S)

theorem finrank_hom_blk_left (U : Rep ℂ d₀ d₁) :
    finrank ℂ (AHom (T.blk U) S) = finrank ℂ (B0078.Rep.Hom U (KMod.std (T.FR S))) := by
  rw [(T.homEquivFR (S := S) U).finrank_eq, Rep.finrank_hom, (KMod.isoRealize _ _ _).hdim_right]
  rfl

def FL : Rep ℂ (finrank ℂ (T.dual.FR fun a => (S a)ᵀ).V₁)
    (finrank ℂ (T.dual.FR fun a => (S a)ᵀ).V₀) :=
  Rep.tr (KMod.std (T.dual.FR fun a => (S a)ᵀ))

theorem finrank_hom_blk_right (U : Rep ℂ d₀ d₁) :
    finrank ℂ (AHom S (T.blk U)) = finrank ℂ (B0078.Rep.Hom (T.FL S) U) := by
  rw [(homTranspose S (T.blk U)).finrank_eq]
  have h : (fun a => (T.blk U a)ᵀ) = fun a => (T.dual.blk (Rep.tr U) a).submatrix
      (Equiv.sumComm _ _) (Equiv.sumComm _ _) := funext fun a => T.blk_transpose U a
  rw [h, (homReindexLeft (T.dual.blk (Rep.tr U)) (fun a => (S a)ᵀ) (Equiv.sumComm _ _)).finrank_eq,
    T.dual.finrank_hom_blk_left,
    (Rep.trHom _ _).finrank_eq, Rep.tr_tr]
  rfl

end Tri

end

end B0078.Algebras
