module

public import B0078.Algebras.Kernel
public import B0078.Algebras.Quotient

@[expose] public section

open Module Matrix MvPolynomial

namespace B0078.Algebras

noncomputable section

variable {A : Type*} {n m : ℕ}

abbrev Crd (A : Type*) (n : ℕ) := A × Fin n × Fin n

def vec (f : Matrix (Fin n) (Fin m) ℂ) : Fin n × Fin m → ℂ := fun p => f p.1 p.2

def unvec (v : Fin n × Fin m → ℂ) : Matrix (Fin n) (Fin m) ℂ := Matrix.of fun i j => v (i, j)

lemma unvec_vec (f : Matrix (Fin n) (Fin m) ℂ) : unvec (vec f) = f := rfl

def vecL : Matrix (Fin n) (Fin m) ℂ →ₗ[ℂ] (Fin n × Fin m → ℂ) where
  toFun := vec
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma vec_injective : Function.Injective (vec : Matrix (Fin n) (Fin m) ℂ → _) :=
  fun f g h => by rw [← unvec_vec f, h, unvec_vec]

def homL (B : A → Matrix (Fin m) (Fin m) ℂ) :
    A × Fin n × Fin m → Fin n × Fin m → MvPolynomial (Crd A n) ℂ :=
  fun r p => (if p.1 = r.2.1 then C (B r.1 p.2 r.2.2) else 0) -
    (if p.2 = r.2.2 then X (r.1, r.2.1, p.1) else 0)

lemma homL_sum (B : A → Matrix (Fin m) (Fin m) ℂ) (σ : A → Matrix (Fin n) (Fin n) ℂ)
    (f : Matrix (Fin n) (Fin m) ℂ) (a : A) (i : Fin n) (j : Fin m) :
    ∑ p, eval (MatRep.flat σ) (homL B (a, i, j) p) * vec f p =
      (f * B a) i j - (σ a * f) i j := by
  simp only [homL, map_sub, apply_ite (eval _), eval_C, eval_X, map_zero, sub_mul, ite_mul,
    zero_mul, Finset.sum_sub_distrib, Fintype.sum_prod_type, vec, MatRep.flat,
    Matrix.mul_apply]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j' _ => ?_
    rw [Finset.sum_ite_eq']
    simp [mul_comm]
  · refine Finset.sum_congr rfl fun i' _ => ?_
    rw [Finset.sum_ite_eq']
    simp

lemma mem_kerAt_homL (B : A → Matrix (Fin m) (Fin m) ℂ) (σ : A → Matrix (Fin n) (Fin n) ℂ)
    (f : Matrix (Fin n) (Fin m) ℂ) :
    vec f ∈ kerAt (homL B) (MatRep.flat σ) ↔ f ∈ AHom B σ := by
  constructor
  · intro h a
    ext i j
    have := h (a, i, j)
    rw [homL_sum] at this
    exact sub_eq_zero.mp this
  · intro h r
    obtain ⟨a, i, j⟩ := r
    rw [homL_sum, h a, sub_self]

section Vertex

variable (pr : HomData A) (x₀ : Crd A n → ℂ) (B : A → Matrix (Fin m) (Fin m) ℂ)

structure VData where
  FW : KerFamily (homL (n := n) B) x₀
  FH : KerFamily (homL (n := n) pr.C) x₀
  r : ℕ
  bC : Basis (Fin r) ℂ (AHom B pr.C)

namespace VData

variable {pr x₀ B} (D : VData pr x₀ B)

def dpoly (col : Fin D.FH.w × Fin D.r) : Fin n × Fin m → MvPolynomial (Crd A n) ℂ :=
  fun p => ∑ l, D.FH.u col.1 (p.1, l) * C ((D.bC col.2).1 l p.2)

def Ypoly (col : Fin D.FH.w × Fin D.r) (c : Fin D.FW.w) : MvPolynomial (Crd A n) ℂ :=
  ∑ p, C (D.FW.π c p) * D.dpoly col p

def uH (x : Crd A n → ℂ) (k : Fin D.FH.w) : Matrix (Fin n) (Fin pr.c) ℂ :=
  unvec fun p => eval x (D.FH.u k p)

def uW (x : Crd A n → ℂ) (k : Fin D.FW.w) : Matrix (Fin n) (Fin m) ℂ :=
  unvec fun p => eval x (D.FW.u k p)

def Yx (x : Crd A n → ℂ) : Matrix (Fin D.FW.w) (Fin D.FH.w × Fin D.r) ℂ :=
  fun c col => eval x (D.Ypoly col c)

lemma eval_Ypoly (x : Crd A n → ℂ) (col : Fin D.FH.w × Fin D.r) :
    (fun c => eval x (D.Ypoly col c)) = D.FW.π *ᵥ vec (D.uH x col.1 * (D.bC col.2).1) := by
  funext c
  simp only [Ypoly, dpoly, map_sum, map_mul, eval_C, mulVec, dotProduct, vec, uH, unvec,
    Matrix.mul_apply, of_apply]

def piW (σ : A → Matrix (Fin n) (Fin n) ℂ) : AHom B σ →ₗ[ℂ] (Fin D.FW.w → ℂ) :=
  D.FW.π.mulVecLin ∘ₗ vecL ∘ₗ (AHom B σ).subtype

def GenericW (σ : A → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  eval (MatRep.flat σ) D.FW.h ≠ 0 ∧
    finrank ℂ (kerAt (homL B) (MatRep.flat σ)) = D.FW.w

def GenericH (σ : A → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  eval (MatRep.flat σ) D.FH.h ≠ 0 ∧
    finrank ℂ (kerAt (homL pr.C) (MatRep.flat σ)) = D.FH.w

variable {σ : A → Matrix (Fin n) (Fin n) ℂ}

lemma uW_mem (hW : D.GenericW σ) (k : Fin D.FW.w) : D.uW (MatRep.flat σ) k ∈ AHom B σ :=
  (mem_kerAt_homL B σ _).1 (D.FW.mem _ hW.1 hW.2 k)

lemma uH_mem (hH : D.GenericH σ) (k : Fin D.FH.w) :
    D.uH (MatRep.flat σ) k ∈ AHom pr.C σ :=
  (mem_kerAt_homL pr.C σ _).1 (D.FH.mem _ hH.1 hH.2 k)

lemma piW_uW (k : Fin D.FW.w) (hk : D.uW (MatRep.flat σ) k ∈ AHom B σ) :
    D.piW σ ⟨_, hk⟩ = Pi.single k (eval (MatRep.flat σ) D.FW.h) :=
  D.FW.proj _ k

lemma piW_injective (hW : D.GenericW σ) : Function.Injective (D.piW σ) := by
  intro f g hfg
  have h := D.FW.inj _ hW.1 (vec (f.1 - g.1)) ((mem_kerAt_homL B σ _).2
    ((AHom B σ).sub_mem f.2 g.2)) (by
      have : D.piW σ (f - g) = 0 := by rw [map_sub, hfg, sub_self]
      exact this)
  exact Subtype.ext (sub_eq_zero.mp (vec_injective (by rw [h]; rfl)))

lemma piW_surjective (hW : D.GenericW σ) : Function.Surjective (D.piW σ) := by
  intro y
  refine ⟨∑ k, (y k / eval (MatRep.flat σ) D.FW.h) • ⟨_, D.uW_mem hW k⟩, ?_⟩
  rw [map_sum]
  simp only [map_smul, D.piW_uW]
  funext c
  simp [Pi.single_apply, div_mul_cancel₀ _ hW.1]

lemma uH_span (hH : D.GenericH σ) (g : Matrix (Fin n) (Fin pr.c) ℂ) (hg : g ∈ AHom pr.C σ) :
    g = ∑ k, ((D.FH.π *ᵥ vec g) k / eval (MatRep.flat σ) D.FH.h) •
      D.uH (MatRep.flat σ) k := by
  have h := D.FH.repr hH.1 hH.2 ((mem_kerAt_homL pr.C σ g).2 hg)
  apply vec_injective
  refine h.trans ?_
  funext p
  simp [vec, uH, unvec, Finset.sum_apply, Matrix.sum_apply]

def piM : Matrix (Fin n) (Fin m) ℂ →ₗ[ℂ] (Fin D.FW.w → ℂ) := D.FW.π.mulVecLin ∘ₗ vecL

lemma piW_eq (f : AHom B σ) : D.piW σ f = D.piM f.1 := rfl

lemma piM_gen (k : Fin D.FH.w) (t : Fin D.r) :
    D.piM (D.uH (MatRep.flat σ) k * (D.bC t).1) =
      fun c => D.Yx (MatRep.flat σ) c (k, t) :=
  (D.eval_Ypoly _ (k, t)).symm

lemma piM_gen_mem (k : Fin D.FH.w) (t : Fin D.r) :
    D.piM (D.uH (MatRep.flat σ) k * (D.bC t).1) ∈
      LinearMap.range (D.Yx (MatRep.flat σ)).mulVecLin := by
  refine ⟨Pi.single (k, t) 1, ?_⟩
  rw [piM_gen]
  funext c
  simp [mulVec, dotProduct, Pi.single_apply]

lemma piM_mem_of_Dsp (hH : D.GenericH σ) {f : Matrix (Fin n) (Fin m) ℂ} (hf : f ∈ pr.Dsp B σ) :
    D.piM f ∈ LinearMap.range (D.Yx (MatRep.flat σ)).mulVecLin := by
  refine Submodule.span_induction (p := fun f _ =>
    D.piM f ∈ LinearMap.range (D.Yx (MatRep.flat σ)).mulVecLin) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨g, hg, h, hh, rfl⟩
    set c := fun k => (D.FH.π *ᵥ vec g) k / eval (MatRep.flat σ) D.FH.h
    have hg' : g = ∑ k, c k • D.uH (MatRep.flat σ) k := D.uH_span hH g hg
    have hh' : h = ∑ t, D.bC.repr ⟨h, hh⟩ t • (D.bC t).1 := by
      have := congrArg Subtype.val (D.bC.sum_repr ⟨h, hh⟩)
      rw [Submodule.coe_sum] at this
      simp only [Submodule.coe_smul] at this
      exact this.symm
    rw [hg', hh', Matrix.sum_mul]
    simp only [Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, map_sum, map_smul]
    exact Submodule.sum_mem _ fun k _ => Submodule.sum_mem _ fun t _ =>
      Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (D.piM_gen_mem k t))
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro f g _ _ hf hg; rw [map_add]; exact Submodule.add_mem _ hf hg
  · intro c f _ hf; rw [map_smul]; exact Submodule.smul_mem _ _ hf

lemma mem_Dsp_iff (hW : D.GenericW σ) (hH : D.GenericH σ) (f : AHom B σ) :
    f.1 ∈ pr.Dsp B σ ↔
      D.piW σ f ∈ LinearMap.range (D.Yx (MatRep.flat σ)).mulVecLin := by
  constructor
  · intro hf
    exact D.piM_mem_of_Dsp hH hf
  · rintro ⟨y, hy⟩
    let g : Matrix (Fin n) (Fin m) ℂ :=
      ∑ col, y col • (D.uH (MatRep.flat σ) col.1 * (D.bC col.2).1)
    have hgD : g ∈ pr.Dsp B σ := Submodule.sum_mem _ fun col _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨_, D.uH_mem hH col.1, _, (D.bC col.2).2, rfl⟩)
    have hgA : g ∈ AHom B σ := pr.Dsp_le B σ hgD
    have hpg : D.piM g = D.piM f.1 := by
      rw [← piW_eq, ← hy]
      simp only [g, map_sum, map_smul, D.piM_gen]
      funext c
      simp [mulVec, dotProduct, mul_comm]
    have : f = ⟨g, hgA⟩ := D.piW_injective hW (by rw [piW_eq, piW_eq]; exact hpg.symm)
    rw [this]
    exact hgD

end VData

end Vertex

end

end B0078.Algebras
