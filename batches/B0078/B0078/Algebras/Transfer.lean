module

public import B0078.Algebras.Cokernel
public import B0078.Catalyst.Chain

@[expose] public section

open Module Matrix MvPolynomial

namespace B0078.Algebras

noncomputable section

variable {A : Type*} {n m : ℕ}

def kerEquivHom (B : A → Matrix (Fin m) (Fin m) ℂ) (σ : A → Matrix (Fin n) (Fin n) ℂ) :
    AHom B σ ≃ₗ[ℂ] kerAt (homL B) (MatRep.flat σ) where
  toFun f := ⟨vec f.1, (mem_kerAt_homL B σ f.1).2 f.2⟩
  invFun v := ⟨unvec v.1, (mem_kerAt_homL B σ _).1 v.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

lemma finrank_kerAt_homL (B : A → Matrix (Fin m) (Fin m) ℂ) (σ : A → Matrix (Fin n) (Fin n) ℂ) :
    finrank ℂ (kerAt (homL B) (MatRep.flat σ)) = finrank ℂ (AHom B σ) :=
  (kerEquivHom B σ).finrank_eq.symm

namespace HomData

variable (pr : HomData A)

def isoConj (g : GL (Fin n) ℂ) (ρ : A → Matrix (Fin n) (Fin n) ℂ) :
    KMod.Iso (pr.G (MatRep.conj g ρ)) (pr.G ρ) :=
  pr.isoOfInv (conj_inv_mem g ρ) (conj_mem g ρ) (Units.mul_inv g) (Units.inv_mul g)

end HomData

structure TData (pr : HomData A) (x₀ : Crd A n → ℂ) where
  D₀ : VData pr x₀ pr.B₀
  D₁ : VData pr x₀ pr.B₁
  FQ₀ : KerFamily D₀.Lq x₀
  FQ₁ : KerFamily D₁.Lq x₀

namespace TData

variable {pr : HomData A} {x₀ : Crd A n → ℂ} (T : TData pr x₀)

def bvec (x : Crd A n → ℂ) (s : Fin T.FQ₀.w) : Matrix (Fin n) (Fin pr.m₀) ℂ :=
  ∑ c, T.FQ₀.π s c • T.D₀.uW x c

def transferRep (x : Crd A n → ℂ) : Rep ℂ T.FQ₀.w T.FQ₁.w := fun j s' s =>
  (T.D₁.qx T.FQ₁ x *ᵥ (T.D₁.FW.π *ᵥ vec (T.bvec x s * pr.arr j))) s'

def transferPoly : Rep.Coord T.FQ₀.w T.FQ₁.w → MvPolynomial (Crd A n) ℂ := fun i =>
  ∑ c, T.FQ₁.u i.2.1 c * ∑ p, C (T.D₁.FW.π c p) *
    ∑ k, (∑ c₀, C (T.FQ₀.π i.2.2 c₀) * T.D₀.FW.u c₀ (p.1, k)) * C (pr.arr i.1 k p.2)

lemma eval_transferPoly (x : Crd A n → ℂ) (i : Rep.Coord T.FQ₀.w T.FQ₁.w) :
    eval x (T.transferPoly i) = Rep.flat (T.transferRep x) i := by
  obtain ⟨j, s', s⟩ := i
  simp only [transferPoly, transferRep, Rep.flat, map_sum, map_mul, eval_C, mulVec, dotProduct,
    VData.qx, vec, bvec, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    VData.uW, unvec, of_apply, Finset.sum_mul]

def htot : MvPolynomial (Crd A n) ℂ :=
  T.D₀.FW.h * T.D₁.FW.h * T.D₀.FH.h * T.D₁.FH.h * T.FQ₀.h * T.FQ₁.h

variable {σ : A → Matrix (Fin n) (Fin n) ℂ}

structure Generic (σ : A → Matrix (Fin n) (Fin n) ℂ) : Prop where
  W₀ : T.D₀.GenericW σ
  W₁ : T.D₁.GenericW σ
  H₀ : T.D₀.GenericH σ
  H₁ : T.D₁.GenericH σ
  Q₀ : T.D₀.GenericQ T.FQ₀ σ
  Q₁ : T.D₁.GenericQ T.FQ₁ σ

def kerMapM {B : A → Matrix (Fin m) (Fin m) ℂ} (D : VData pr x₀ B) (FQ : KerFamily D.Lq x₀)
    (x : Crd A n → ℂ) : Matrix (Fin n) (Fin m) ℂ →ₗ[ℂ] (Fin FQ.w → ℂ) :=
  (D.qx FQ x).mulVecLin ∘ₗ D.piM

lemma piM_bvec (x : Crd A n → ℂ) (s : Fin T.FQ₀.w) :
    T.D₀.piM (T.bvec x s) = eval x T.D₀.FW.h • fun c => T.FQ₀.π s c := by
  have h : ∀ c, T.D₀.piM (T.D₀.uW x c) = Pi.single c (eval x T.D₀.FW.h) :=
    fun c => T.D₀.FW.proj x c
  simp only [bvec, map_sum, map_smul, h]
  funext c'
  simp [Pi.single_apply, mul_comm]

lemma kerMapM_bvec (x : Crd A n → ℂ) (s : Fin T.FQ₀.w) :
    kerMapM T.D₀ T.FQ₀ x (T.bvec x s) = (eval x T.D₀.FW.h * eval x T.FQ₀.h) • Pi.single s 1 := by
  rw [kerMapM, LinearMap.comp_apply, piM_bvec, map_smul, Matrix.mulVecLin_apply]
  have h : T.D₀.qx T.FQ₀ x *ᵥ (fun c => T.FQ₀.π s c) =
      fun s'' => (Pi.single s'' (eval x T.FQ₀.h) : Fin T.FQ₀.w → ℂ) s := by
    funext s''
    have := congrFun (T.FQ₀.proj x s'') s
    simp only [mulVec, dotProduct, VData.qx] at this ⊢
    rw [← this]
    exact Finset.sum_congr rfl fun c _ => mul_comm _ _
  rw [h]
  funext s''
  by_cases hs : s'' = s
  · subst hs; simp
  · simp [Pi.single_apply, hs, Ne.symm hs]

lemma bvec_mem (hg : T.Generic σ) (s : Fin T.FQ₀.w) :
    T.bvec (MatRep.flat σ) s ∈ AHom pr.B₀ σ :=
  Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (T.D₀.uW_mem hg.W₀ c)

lemma kerMapM_arr (hg : T.Generic σ) (j : Fin 3) (f : AHom pr.B₀ σ) :
    (eval (MatRep.flat σ) T.D₀.FW.h * eval (MatRep.flat σ) T.FQ₀.h) •
        kerMapM T.D₁ T.FQ₁ (MatRep.flat σ) (f.1 * pr.arr j) =
      T.transferRep (MatRep.flat σ) j *ᵥ kerMapM T.D₀ T.FQ₀ (MatRep.flat σ) f.1 := by
  set x := MatRep.flat σ
  have hc₀ : eval x T.D₀.FW.h * eval x T.FQ₀.h ≠ 0 := mul_ne_zero hg.W₀.1 hg.Q₀.1
  set t := kerMapM T.D₀ T.FQ₀ x f.1
  let g : Matrix (Fin n) (Fin pr.m₀) ℂ :=
    f.1 - ∑ s, (t s / (eval x T.D₀.FW.h * eval x T.FQ₀.h)) • T.bvec x s
  have hgA : g ∈ AHom pr.B₀ σ := Submodule.sub_mem _ f.2
    (Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (T.bvec_mem hg s))
  have hg0 : kerMapM T.D₀ T.FQ₀ x g = 0 := by
    simp only [g, map_sub, map_sum, map_smul, T.kerMapM_bvec x]
    funext s'
    simp [Pi.single_apply, smul_smul, t]
    rw [div_mul_cancel₀ _ hc₀, sub_self]
  have hgD : g ∈ pr.Dsp pr.B₀ σ :=
    (T.D₀.kerMap_eq_zero_iff T.FQ₀ hg.W₀ hg.H₀ hg.Q₀ ⟨g, hgA⟩).1 hg0
  have hgD₁ : g * pr.arr j ∈ pr.Dsp pr.B₁ σ := pr.Dsp_mul_right (pr.arr_mem j) σ hgD
  have hg1 : kerMapM T.D₁ T.FQ₁ x (g * pr.arr j) = 0 :=
    (T.D₁.kerMap_eq_zero_iff T.FQ₁ hg.W₁ hg.H₁ hg.Q₁ ⟨_, pr.Dsp_le _ _ hgD₁⟩).2 hgD₁
  have hf : f.1 * pr.arr j = g * pr.arr j +
      ∑ s, (t s / (eval x T.D₀.FW.h * eval x T.FQ₀.h)) • (T.bvec x s * pr.arr j) := by
    simp only [g, Matrix.sub_mul, Matrix.sum_mul, Matrix.smul_mul]
    abel
  rw [hf, map_add, hg1, zero_add, map_sum]
  simp only [map_smul, Finset.smul_sum, smul_smul]
  funext s'
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [mul_div_cancel₀ _ hc₀, mul_comm]
  rfl

def isoTransferRep (hg : T.Generic σ) :
    KMod.Iso (pr.G σ) (Rep.toKMod (T.transferRep (MatRep.flat σ))) where
  e₀ := T.D₀.Gequiv T.FQ₀ hg.W₀ hg.H₀ hg.Q₀
  e₁ := (T.D₁.Gequiv T.FQ₁ hg.W₁ hg.H₁ hg.Q₁).trans (LinearEquiv.smulOfNeZero ℂ _ _
    (mul_ne_zero hg.W₀.1 hg.Q₀.1))
  comm j := by
    refine LinearMap.ext fun y => ?_
    induction y using Submodule.Quotient.induction_on with
    | H f =>
      show (eval (MatRep.flat σ) T.D₀.FW.h * eval (MatRep.flat σ) T.FQ₀.h) •
          T.D₁.Gequiv T.FQ₁ hg.W₁ hg.H₁ hg.Q₁ (Submodule.Quotient.mk (pr.arrMap j σ f)) =
        Matrix.toLin' (T.transferRep (MatRep.flat σ) j)
          (T.D₀.Gequiv T.FQ₀ hg.W₀ hg.H₀ hg.Q₀ (Submodule.Quotient.mk f))
      rw [VData.Gequiv_mk, VData.Gequiv_mk, Matrix.toLin'_apply]
      exact T.kerMapM_arr hg j f

end TData

end

end B0078.Algebras
