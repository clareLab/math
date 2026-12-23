module

public import B0078.Algebras.Hom
public import B0078.Kronecker.Rep

@[expose] public section

open Module Matrix

namespace B0078.Algebras

noncomputable section

structure Tri (A : Type*) where
  p : ℕ
  q : ℕ
  P : A → Matrix (Fin p) (Fin p) ℂ
  Q : A → Matrix (Fin q) (Fin q) ℂ
  R : Fin 3 → A → Matrix (Fin q) (Fin p) ℂ

abbrev Idx (p q d₀ d₁ : ℕ) := (Fin p × Fin d₀) ⊕ (Fin q × Fin d₁)

def Rep.tr {d₀ d₁ : ℕ} (U : Rep ℂ d₀ d₁) : Rep ℂ d₁ d₀ := fun j => (U j)ᵀ

namespace Tri

variable {A : Type*} (T : Tri A) {d₀ d₁ e₀ e₁ f₀ f₁ : ℕ}

def blk (U : Rep ℂ d₀ d₁) (a : A) : Matrix (Idx T.p T.q d₀ d₁) (Idx T.p T.q d₀ d₁) ℂ :=
  fromBlocks (kroneckerMap (· * ·) (T.P a) 1) 0 (∑ j, kroneckerMap (· * ·) (T.R j a) (U j))
    (kroneckerMap (· * ·) (T.Q a) 1)

def bmap (g : Matrix (Fin e₀) (Fin d₀) ℂ × Matrix (Fin e₁) (Fin d₁) ℂ) :
    Matrix (Idx T.p T.q e₀ e₁) (Idx T.p T.q d₀ d₁) ℂ :=
  fromBlocks (kroneckerMap (· * ·) 1 g.1) 0 0 (kroneckerMap (· * ·) 1 g.2)

lemma bmap_mem {U : Rep ℂ d₀ d₁} {V : Rep ℂ e₀ e₁}
    {g : Matrix (Fin e₀) (Fin d₀) ℂ × Matrix (Fin e₁) (Fin d₁) ℂ} (hg : g ∈ Rep.Hom U V) :
    T.bmap g ∈ AHom (T.blk U) (T.blk V) := by
  intro a
  simp only [bmap, blk, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero,
    zero_add, Matrix.mul_sum, Matrix.sum_mul, ← mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one, Finset.sum_const_zero]
  refine fromBlocks_inj.2 ⟨rfl, rfl, ?_, rfl⟩
  exact Finset.sum_congr rfl fun j _ => by rw [hg j]

lemma bmap_mul (g : Matrix (Fin e₀) (Fin d₀) ℂ × Matrix (Fin e₁) (Fin d₁) ℂ)
    (g' : Matrix (Fin f₀) (Fin e₀) ℂ × Matrix (Fin f₁) (Fin e₁) ℂ) :
    T.bmap g' * T.bmap g = T.bmap (g'.1 * g.1, g'.2 * g.2) := by
  simp only [bmap, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    ← mul_kronecker_mul, Matrix.one_mul]

lemma bmap_add (g g' : Matrix (Fin e₀) (Fin d₀) ℂ × Matrix (Fin e₁) (Fin d₁) ℂ) :
    T.bmap (g + g') = T.bmap g + T.bmap g' := by
  simp only [bmap, Prod.fst_add, Prod.snd_add, kronecker_add, fromBlocks_add, add_zero]

lemma bmap_smul (r : ℂ) (g : Matrix (Fin e₀) (Fin d₀) ℂ × Matrix (Fin e₁) (Fin d₁) ℂ) :
    T.bmap (r • g) = r • T.bmap g := by
  simp only [bmap, Prod.smul_fst, Prod.smul_snd, kronecker_smul, fromBlocks_smul, smul_zero]

abbrev dual : Tri A := ⟨T.q, T.p, fun a => (T.Q a)ᵀ, fun a => (T.P a)ᵀ, fun j a => (T.R j a)ᵀ⟩

lemma blk_transpose (U : Rep ℂ d₀ d₁) (a : A) :
    (T.blk U a)ᵀ = (T.dual.blk (Rep.tr U) a).submatrix Sum.swap Sum.swap := by
  rw [blk, blk, fromBlocks_transpose, fromBlocks_submatrix_sum_swap_sum_swap]
  simp only [← kroneckerMap_transpose, transpose_one, transpose_zero, Matrix.transpose_sum]
  rfl

end Tri

variable {A : Type*} [Ring A] [Algebra ℂ A] (E : ExactFunctor A) {d₀ d₁ : ℕ}

abbrev tri : Tri A := ⟨E.p, E.q, ⇑E.P, ⇑E.Q, fun j => ⇑(E.R j)⟩

lemma obj_eq (U : Rep ℂ d₀ d₁) :
    E.obj U = fun a => ((tri E).blk U a).submatrix (blockIdx E.p E.q d₀ d₁)
      (blockIdx E.p E.q d₀ d₁) := rfl

lemma map_eq {e₀ e₁ : ℕ} (g : Matrix (Fin e₀) (Fin d₀) ℂ × Matrix (Fin e₁) (Fin d₁) ℂ) :
    E.map g = ((tri E).bmap g).submatrix (blockIdx E.p E.q e₀ e₁)
      (blockIdx E.p E.q d₀ d₁) := rfl

lemma R_one (j : Fin 3) : E.R j 1 = 0 := by
  have h := E.map_mul j 1 1
  simp only [mul_one, map_one, Matrix.one_mul, Matrix.mul_one] at h
  simpa using h

def blkLin (U : Rep ℂ d₀ d₁) :
    A →ₗ[ℂ] Matrix (Idx E.p E.q d₀ d₁) (Idx E.p E.q d₀ d₁) ℂ where
  toFun := (tri E).blk U
  map_add' a b := by
    simp only [Tri.blk, tri, map_add, add_kronecker, Finset.sum_add_distrib, fromBlocks_add,
      add_zero]
  map_smul' r a := by
    simp only [Tri.blk, tri, map_smul, smul_kronecker, ← Finset.smul_sum, fromBlocks_smul,
      smul_zero, RingHom.id_apply]

def blkAlg (U : Rep ℂ d₀ d₁) :
    A →ₐ[ℂ] Matrix (Idx E.p E.q d₀ d₁) (Idx E.p E.q d₀ d₁) ℂ :=
  AlgHom.ofLinearMap (blkLin E U)
    (by
      show (tri E).blk U 1 = 1
      simp only [Tri.blk, tri, map_one, R_one, zero_kronecker, Finset.sum_const_zero,
        one_kronecker_one, fromBlocks_one])
    (fun a b => by
      show (tri E).blk U (a * b) = (tri E).blk U a * (tri E).blk U b
      simp only [Tri.blk, tri, map_mul, E.map_mul, fromBlocks_multiply, Matrix.mul_zero,
        Matrix.zero_mul, add_zero, zero_add, Matrix.mul_sum, Matrix.sum_mul,
        ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, add_kronecker,
        Finset.sum_add_distrib, Finset.sum_const_zero]
      refine fromBlocks_inj.2 ⟨rfl, rfl, add_comm _ _, rfl⟩)

def objAlg (U : Rep ℂ d₀ d₁) :
    A →ₐ[ℂ] Matrix (Fin (E.p * d₀ + E.q * d₁)) (Fin (E.p * d₀ + E.q * d₁)) ℂ :=
  (Matrix.reindexAlgEquiv ℂ ℂ (blockIdx E.p E.q d₀ d₁).symm).toAlgHom.comp
    (blkAlg E U)

lemma objAlg_coe (U : Rep ℂ d₀ d₁) : ⇑(objAlg E U) = E.obj U := by
  funext a
  simp [objAlg, blkAlg, blkLin, obj_eq, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply]

end

end B0078.Algebras
