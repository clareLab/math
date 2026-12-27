module

public import B0078.Algebras.Hom
public import B0078.Modules.Matrices

@[expose] public section

open Module Matrix

namespace B0078.Algebras

noncomputable section

structure HomData (A : Type*) where
  m₀ : ℕ
  m₁ : ℕ
  B₀ : A → Matrix (Fin m₀) (Fin m₀) ℂ
  B₁ : A → Matrix (Fin m₁) (Fin m₁) ℂ
  arr : Fin 3 → Matrix (Fin m₀) (Fin m₁) ℂ
  arr_mem : ∀ j, arr j ∈ AHom B₁ B₀
  c : ℕ
  C : A → Matrix (Fin c) (Fin c) ℂ

namespace HomData

variable {A : Type*} (pr : HomData A) {κ κ' κ'' : Type} [Fintype κ] [Fintype κ'] [Fintype κ'']
  {m : ℕ}

def Dsp (B : A → Matrix (Fin m) (Fin m) ℂ) (σ : A → Matrix κ κ ℂ) :
    Submodule ℂ (Matrix κ (Fin m) ℂ) :=
  Submodule.span ℂ {f | ∃ g ∈ AHom pr.C σ, ∃ h ∈ AHom B pr.C, f = g * h}

lemma Dsp_le (B : A → Matrix (Fin m) (Fin m) ℂ) (σ : A → Matrix κ κ ℂ) :
    pr.Dsp B σ ≤ AHom B σ :=
  Submodule.span_le.2 fun _ ⟨_, hg, _, hh, he⟩ => he ▸ AHom.mul_mem hg hh

def Gq (B : A → Matrix (Fin m) (Fin m) ℂ) (σ : A → Matrix κ κ ℂ) : Submodule ℂ (AHom B σ) :=
  (pr.Dsp B σ).comap (AHom B σ).subtype

abbrev Gv (B : A → Matrix (Fin m) (Fin m) ℂ) (σ : A → Matrix κ κ ℂ) : Type :=
  AHom B σ ⧸ pr.Gq B σ

lemma mem_Gq {B : A → Matrix (Fin m) (Fin m) ℂ} {σ : A → Matrix κ κ ℂ} (f : AHom B σ) :
    f ∈ pr.Gq B σ ↔ f.1 ∈ pr.Dsp B σ := Iff.rfl

def arrMap (j : Fin 3) (σ : A → Matrix κ κ ℂ) : AHom pr.B₀ σ →ₗ[ℂ] AHom pr.B₁ σ where
  toFun f := ⟨f.1 * pr.arr j, AHom.mul_mem f.2 (pr.arr_mem j)⟩
  map_add' _ _ := Subtype.ext (Matrix.add_mul _ _ _)
  map_smul' _ _ := Subtype.ext (Matrix.smul_mul _ _ _)

lemma Dsp_mul_right {m' : ℕ} {B : A → Matrix (Fin m) (Fin m) ℂ}
    {B' : A → Matrix (Fin m') (Fin m') ℂ} {X : Matrix (Fin m) (Fin m') ℂ} (hX : X ∈ AHom B' B)
    (σ : A → Matrix κ κ ℂ) {f : Matrix κ (Fin m) ℂ} (hf : f ∈ pr.Dsp B σ) :
    f * X ∈ pr.Dsp B' σ := by
  refine Submodule.span_induction (p := fun f _ => f * X ∈ pr.Dsp B' σ) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨g, hg, h, hh, rfl⟩
    exact Submodule.subset_span ⟨g, hg, h * X, AHom.mul_mem hh hX, Matrix.mul_assoc _ _ _⟩
  · simp
  · intro f g _ _ hf hg; rw [Matrix.add_mul]; exact Submodule.add_mem _ hf hg
  · intro c f _ hf; rw [Matrix.smul_mul]; exact Submodule.smul_mem _ c hf

lemma Dsp_mul_left {B : A → Matrix (Fin m) (Fin m) ℂ} {σ : A → Matrix κ κ ℂ}
    {σ' : A → Matrix κ' κ' ℂ} {T : Matrix κ' κ ℂ} (hT : T ∈ AHom σ σ')
    {f : Matrix κ (Fin m) ℂ} (hf : f ∈ pr.Dsp B σ) : T * f ∈ pr.Dsp B σ' := by
  refine Submodule.span_induction (p := fun f _ => T * f ∈ pr.Dsp B σ') ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨g, hg, h, hh, rfl⟩
    exact Submodule.subset_span ⟨T * g, AHom.mul_mem hT hg, h, hh, (Matrix.mul_assoc _ _ _).symm⟩
  · simp
  · intro f g _ _ hf hg; rw [Matrix.mul_add]; exact Submodule.add_mem _ hf hg
  · intro c f _ hf; rw [Matrix.mul_smul]; exact Submodule.smul_mem _ c hf

def G (σ : A → Matrix κ κ ℂ) : KMod where
  V₀ := pr.Gv pr.B₀ σ
  V₁ := pr.Gv pr.B₁ σ
  arr j := (pr.Gq pr.B₀ σ).mapQ (pr.Gq pr.B₁ σ) (pr.arrMap j σ) fun _ hf =>
    pr.Dsp_mul_right (pr.arr_mem j) σ hf

lemma G_arr_mk (σ : A → Matrix κ κ ℂ) (j : Fin 3) (f : AHom pr.B₀ σ) :
    (pr.G σ).arr j (Submodule.Quotient.mk f) = Submodule.Quotient.mk (pr.arrMap j σ f) := rfl

def postMap (B : A → Matrix (Fin m) (Fin m) ℂ) {σ : A → Matrix κ κ ℂ} {σ' : A → Matrix κ' κ' ℂ}
    {T : Matrix κ' κ ℂ} (hT : T ∈ AHom σ σ') : AHom B σ →ₗ[ℂ] AHom B σ' where
  toFun f := ⟨T * f.1, AHom.mul_mem hT f.2⟩
  map_add' _ _ := Subtype.ext (Matrix.mul_add _ _ _)
  map_smul' _ _ := Subtype.ext (Matrix.mul_smul _ _ _)

def qMap (B : A → Matrix (Fin m) (Fin m) ℂ) {σ : A → Matrix κ κ ℂ} {σ' : A → Matrix κ' κ' ℂ}
    {T : Matrix κ' κ ℂ} (hT : T ∈ AHom σ σ') : pr.Gv B σ →ₗ[ℂ] pr.Gv B σ' :=
  (pr.Gq B σ).mapQ (pr.Gq B σ') (postMap B hT) fun _ hf => pr.Dsp_mul_left hT hf

lemma qMap_mk (B : A → Matrix (Fin m) (Fin m) ℂ) {σ : A → Matrix κ κ ℂ}
    {σ' : A → Matrix κ' κ' ℂ} {T : Matrix κ' κ ℂ} (hT : T ∈ AHom σ σ') (f : AHom B σ) :
    pr.qMap B hT (Submodule.Quotient.mk f) = Submodule.Quotient.mk ⟨T * f.1, AHom.mul_mem hT f.2⟩ :=
  rfl

lemma qMap_comp (B : A → Matrix (Fin m) (Fin m) ℂ) {σ : A → Matrix κ κ ℂ}
    {σ' : A → Matrix κ' κ' ℂ} {σ'' : A → Matrix κ'' κ'' ℂ} {T : Matrix κ' κ ℂ}
    {T' : Matrix κ'' κ' ℂ} (hT : T ∈ AHom σ σ') (hT' : T' ∈ AHom σ' σ'') (x : pr.Gv B σ) :
    pr.qMap B hT' (pr.qMap B hT x) = pr.qMap B (AHom.mul_mem hT' hT) x := by
  induction x using Submodule.Quotient.induction_on with
  | H f => exact congrArg Submodule.Quotient.mk (Subtype.ext (Matrix.mul_assoc _ _ _).symm)

lemma qMap_one (B : A → Matrix (Fin m) (Fin m) ℂ) [DecidableEq κ] {σ : A → Matrix κ κ ℂ}
    (h : (1 : Matrix κ κ ℂ) ∈ AHom σ σ) (x : pr.Gv B σ) : pr.qMap B h x = x := by
  induction x using Submodule.Quotient.induction_on with
  | H f => exact congrArg Submodule.Quotient.mk (Subtype.ext (Matrix.one_mul _))

lemma qMap_add (B : A → Matrix (Fin m) (Fin m) ℂ) {σ : A → Matrix κ κ ℂ}
    {σ' : A → Matrix κ' κ' ℂ} {T T' : Matrix κ' κ ℂ} (hT : T ∈ AHom σ σ')
    (hT' : T' ∈ AHom σ σ') (x : pr.Gv B σ) :
    pr.qMap B ((AHom σ σ').add_mem hT hT') x = pr.qMap B hT x + pr.qMap B hT' x := by
  induction x using Submodule.Quotient.induction_on with
  | H f =>
    rw [qMap_mk, qMap_mk, qMap_mk, ← Submodule.Quotient.mk_add]
    exact congrArg Submodule.Quotient.mk (Subtype.ext (Matrix.add_mul _ _ _))

lemma qMap_zero (B : A → Matrix (Fin m) (Fin m) ℂ) {σ : A → Matrix κ κ ℂ}
    {σ' : A → Matrix κ' κ' ℂ} (x : pr.Gv B σ) :
    pr.qMap B (AHom σ σ').zero_mem x = 0 := by
  induction x using Submodule.Quotient.induction_on with
  | H f =>
    rw [qMap_mk, ← Submodule.Quotient.mk_zero]
    exact congrArg Submodule.Quotient.mk (Subtype.ext (Matrix.zero_mul _))

lemma qMap_arr {σ : A → Matrix κ κ ℂ} {σ' : A → Matrix κ' κ' ℂ} {T : Matrix κ' κ ℂ}
    (hT : T ∈ AHom σ σ') (j : Fin 3) (x : pr.Gv pr.B₀ σ) :
    pr.qMap pr.B₁ hT ((pr.G σ).arr j x) = (pr.G σ').arr j (pr.qMap pr.B₀ hT x) := by
  induction x using Submodule.Quotient.induction_on with
  | H f =>
    rw [G_arr_mk, qMap_mk, qMap_mk, G_arr_mk]
    exact congrArg Submodule.Quotient.mk (Subtype.ext
      (show T * (f.1 * pr.arr j) = T * f.1 * pr.arr j from (Matrix.mul_assoc _ _ _).symm))

lemma qMap_inv (B : A → Matrix (Fin m) (Fin m) ℂ) [DecidableEq κ] {σ : A → Matrix κ κ ℂ}
    {σ' : A → Matrix κ' κ' ℂ} {T : Matrix κ' κ ℂ} {T' : Matrix κ κ' ℂ} (hT : T ∈ AHom σ σ')
    (hT' : T' ∈ AHom σ' σ) (h : T' * T = 1) (x : pr.Gv B σ) :
    pr.qMap B hT' (pr.qMap B hT x) = x := by
  rw [qMap_comp]
  induction x using Submodule.Quotient.induction_on with
  | H f => exact congrArg Submodule.Quotient.mk (Subtype.ext (by
      show T' * T * f.1 = f.1; rw [h, Matrix.one_mul]))

def isoOfInv [DecidableEq κ] [DecidableEq κ'] {σ : A → Matrix κ κ ℂ} {σ' : A → Matrix κ' κ' ℂ}
    {T : Matrix κ' κ ℂ} {T' : Matrix κ κ' ℂ} (hT : T ∈ AHom σ σ') (hT' : T' ∈ AHom σ' σ)
    (h₁ : T' * T = 1) (h₂ : T * T' = 1) : KMod.Iso (pr.G σ) (pr.G σ') where
  e₀ := LinearEquiv.ofLinearMap (pr.qMap pr.B₀ hT) (pr.qMap pr.B₀ hT')
    (LinearMap.ext fun x => pr.qMap_inv pr.B₀ hT' hT h₂ x)
    (LinearMap.ext fun x => pr.qMap_inv pr.B₀ hT hT' h₁ x)
  e₁ := LinearEquiv.ofLinearMap (pr.qMap pr.B₁ hT) (pr.qMap pr.B₁ hT')
    (LinearMap.ext fun x => pr.qMap_inv pr.B₁ hT' hT h₂ x)
    (LinearMap.ext fun x => pr.qMap_inv pr.B₁ hT hT' h₁ x)
  comm j := LinearMap.ext fun x => pr.qMap_arr hT j x

lemma qMap_eq (B : A → Matrix (Fin m) (Fin m) ℂ) {σ : A → Matrix κ κ ℂ}
    {σ' : A → Matrix κ' κ' ℂ} {T T' : Matrix κ' κ ℂ} (hT : T ∈ AHom σ σ')
    (hT' : T' ∈ AHom σ σ') (h : T = T') (x : pr.Gv B σ) : pr.qMap B hT x = pr.qMap B hT' x := by
  subst h; rfl

lemma one_mem [DecidableEq κ] (σ : A → Matrix κ κ ℂ) : (1 : Matrix κ κ ℂ) ∈ AHom σ σ :=
  fun a => by rw [Matrix.one_mul, Matrix.mul_one]

structure SumData [DecidableEq κ] [DecidableEq κ'] [DecidableEq κ''] (σ : A → Matrix κ κ ℂ)
    (τ₁ : A → Matrix κ' κ' ℂ) (τ₂ : A → Matrix κ'' κ'' ℂ) where
  I₁ : Matrix κ κ' ℂ
  I₂ : Matrix κ κ'' ℂ
  P₁ : Matrix κ' κ ℂ
  P₂ : Matrix κ'' κ ℂ
  hI₁ : I₁ ∈ AHom τ₁ σ
  hI₂ : I₂ ∈ AHom τ₂ σ
  hP₁ : P₁ ∈ AHom σ τ₁
  hP₂ : P₂ ∈ AHom σ τ₂
  h₁₁ : P₁ * I₁ = 1
  h₂₂ : P₂ * I₂ = 1
  h₁₂ : P₁ * I₂ = 0
  h₂₁ : P₂ * I₁ = 0
  hs : I₁ * P₁ + I₂ * P₂ = 1

variable [DecidableEq κ] [DecidableEq κ'] [DecidableEq κ''] {σ : A → Matrix κ κ ℂ}
  {τ₁ : A → Matrix κ' κ' ℂ} {τ₂ : A → Matrix κ'' κ'' ℂ}

def sumEquivOf (D : SumData σ τ₁ τ₂) (B : A → Matrix (Fin m) (Fin m) ℂ) :
    pr.Gv B σ ≃ₗ[ℂ] pr.Gv B τ₁ × pr.Gv B τ₂ :=
  LinearEquiv.ofLinearMap (LinearMap.prod (pr.qMap B D.hP₁) (pr.qMap B D.hP₂))
    (LinearMap.coprod (pr.qMap B D.hI₁) (pr.qMap B D.hI₂))
    (LinearMap.ext fun yz => by
      obtain ⟨y, z⟩ := yz
      show (pr.qMap B D.hP₁ (pr.qMap B D.hI₁ y + pr.qMap B D.hI₂ z),
        pr.qMap B D.hP₂ (pr.qMap B D.hI₁ y + pr.qMap B D.hI₂ z)) = (y, z)
      rw [map_add, map_add, qMap_comp, qMap_comp, qMap_comp, qMap_comp,
        pr.qMap_eq B _ (AHom τ₂ τ₁).zero_mem D.h₁₂, qMap_zero, add_zero,
        pr.qMap_eq B _ (one_mem τ₁) D.h₁₁, qMap_one,
        pr.qMap_eq B _ (AHom τ₁ τ₂).zero_mem D.h₂₁, qMap_zero, zero_add,
        pr.qMap_eq B _ (one_mem τ₂) D.h₂₂, qMap_one])
    (LinearMap.ext fun x => by
      show pr.qMap B D.hI₁ (pr.qMap B D.hP₁ x) + pr.qMap B D.hI₂ (pr.qMap B D.hP₂ x) = x
      rw [qMap_comp, qMap_comp, ← qMap_add, pr.qMap_eq B _ (one_mem σ) D.hs, qMap_one])

def isoSumOf (D : SumData σ τ₁ τ₂) : KMod.Iso (pr.G σ) (KMod.sum (pr.G τ₁) (pr.G τ₂)) where
  e₀ := pr.sumEquivOf D pr.B₀
  e₁ := pr.sumEquivOf D pr.B₁
  comm j := LinearMap.ext fun x => Prod.ext (pr.qMap_arr D.hP₁ j x) (pr.qMap_arr D.hP₂ j x)

end HomData

end

end B0078.Algebras
