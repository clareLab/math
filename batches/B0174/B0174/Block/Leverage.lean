module

public import B0174.Block.Projection
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Data.Fintype.Perm

@[expose] public section

namespace B0174

open Matrix Finset Module Statements

noncomputable section

section CauchyBinet

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem det_mul_eq_sum_fun {w : ℕ} (X : Matrix (Fin w) ι R) (Y : Matrix ι (Fin w) R) :
    (X * Y).det = ∑ p : Fin w → ι, (∏ i, Y (p i) i) * (X.submatrix id p).det := by
  calc (X * Y).det = ∑ σ : Equiv.Perm (Fin w), ∑ p : Fin w → ι,
        ((Equiv.Perm.sign σ : ℤ) : R) * ∏ i, X (σ i) (p i) * Y (p i) i := by
        simp only [det_apply', Matrix.mul_apply, prod_univ_sum, mul_sum, Fintype.piFinset_univ]
    _ = ∑ p : Fin w → ι, (∏ i, Y (p i) i) * (X.submatrix id p).det := by
        rw [sum_comm]
        refine sum_congr rfl fun p _ => ?_
        rw [det_apply', mul_sum]
        refine sum_congr rfl fun σ _ => ?_
        simp only [Matrix.submatrix_apply, id_eq, prod_mul_distrib]
        ring

omit [Fintype ι] [DecidableEq ι] in
theorem det_submatrix_eq_zero_of_not_injective {w : ℕ} (X : Matrix (Fin w) ι R)
    {p : Fin w → ι} (hp : ¬ Function.Injective p) : (X.submatrix id p).det = 0 := by
  unfold Function.Injective at hp
  push Not at hp
  obtain ⟨i, j, hij, hne⟩ := hp
  exact Matrix.det_zero_of_column_eq hne fun a => congrArg (X a) hij

theorem sum_embedding_eq_sum_fun {w : ℕ} (g : (Fin w → ι) → R)
    (hg : ∀ p, ¬ Function.Injective p → g p = 0) :
    ∑ e : Fin w ↪ ι, g e = ∑ p : Fin w → ι, g p := by
  set coeEmb : (Fin w ↪ ι) ↪ (Fin w → ι) :=
    ⟨fun e : Fin w ↪ ι => (⇑e : Fin w → ι), DFunLike.coe_injective⟩ with hcoe
  have hmap : (univ : Finset (Fin w ↪ ι)).map coeEmb =
      univ.filter Function.Injective := by
    ext f
    simp only [hcoe, mem_map, mem_univ, true_and, Function.Embedding.coeFn_mk, mem_filter]
    constructor
    · rintro ⟨e, rfl⟩
      exact e.injective
    · intro hf
      exact ⟨⟨f, hf⟩, rfl⟩
  have h1 : ∑ e : Fin w ↪ ι, g e =
      ∑ f ∈ (univ : Finset (Fin w ↪ ι)).map coeEmb, g f := by
    rw [sum_map]
    rfl
  rw [h1, hmap]
  exact sum_filter_of_ne fun p _ hp => by
    by_contra hni
    exact hp (hg p hni)

def permPrecomp {w : ℕ} (σ : Equiv.Perm (Fin w)) : (Fin w ↪ ι) ≃ (Fin w ↪ ι) where
  toFun e := σ.toEmbedding.trans e
  invFun e := σ.symm.toEmbedding.trans e
  left_inv e := by
    ext i
    simp
  right_inv e := by
    ext i
    simp

theorem factorial_mul_det_mul {w : ℕ} (X : Matrix (Fin w) ι R) (Y : Matrix ι (Fin w) R) :
    (w.factorial : R) * (X * Y).det =
      ∑ e : Fin w ↪ ι, (X.submatrix id e).det * (Y.submatrix e id).det := by
  have h1 : ∀ e : Fin w ↪ ι, (X.submatrix id e).det * (Y.submatrix e id).det =
      ∑ σ : Equiv.Perm (Fin w), (X.submatrix id (permPrecomp σ e)).det *
        ∏ i, Y ((permPrecomp σ e) i) i := by
    intro e
    rw [det_apply' (Y.submatrix e id), mul_sum]
    refine sum_congr rfl fun σ _ => ?_
    have hX : X.submatrix id (permPrecomp σ e) = (X.submatrix id e).submatrix id σ := by
      ext a b
      rfl
    rw [hX, det_permute']
    simp only [Matrix.submatrix_apply, id_eq]
    have : ∀ i, (permPrecomp σ e) i = e (σ i) := fun i => rfl
    simp only [this]
    ring
  simp only [h1]
  rw [sum_comm]
  have h2 : ∀ σ : Equiv.Perm (Fin w), ∑ e : Fin w ↪ ι, (X.submatrix id (permPrecomp σ e)).det *
      ∏ i, Y ((permPrecomp σ e) i) i =
      ∑ e : Fin w ↪ ι, (X.submatrix id e).det * ∏ i, Y (e i) i := fun σ =>
    Fintype.sum_equiv (permPrecomp σ) _ _ fun _ => rfl
  simp only [h2, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  congr 1
  rw [det_mul_eq_sum_fun, sum_embedding_eq_sum_fun
    (fun p => (X.submatrix id p).det * ∏ i, Y (p i) i)]
  · refine sum_congr rfl fun p _ => ?_
    ring
  · intro p hp
    simp [det_submatrix_eq_zero_of_not_injective X hp]

end CauchyBinet

section Leverage

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ℕ}

omit [Fintype ι] [DecidableEq ι] in
theorem det_conjTranspose_submatrix_mul (N : Matrix ι (Fin w) ℂ) (e : Fin w ↪ ι) :
    (Nᴴ.submatrix id e).det * (N.submatrix e id).det =
      (Complex.normSq (N.submatrix e id).det : ℂ) := by
  have h : Nᴴ.submatrix id e = (N.submatrix e id)ᴴ := by
    ext a b
    simp
  rw [h, det_conjTranspose, Complex.normSq_eq_conj_mul_self, Complex.star_def]

theorem factorial_mul_det_gram (N : Matrix ι (Fin w) ℂ) :
    (w.factorial : ℂ) * (Nᴴ * N).det =
      ∑ e : Fin w ↪ ι, (Complex.normSq (N.submatrix e id).det : ℂ) := by
  rw [factorial_mul_det_mul]
  exact sum_congr rfl fun e _ => det_conjTranspose_submatrix_mul N e

theorem gram_updateRow_zero (N : Matrix ι (Fin w) ℂ) (k : ι) :
    (N.updateRow k 0)ᴴ * N.updateRow k 0 =
      Nᴴ * N + (N.submatrix (fun _ : Unit => k) id)ᴴ * (-(N.submatrix (fun _ : Unit => k) id)) := by
  ext i j
  simp only [Matrix.add_apply, Matrix.mul_apply, conjTranspose_apply, updateRow_apply,
    Matrix.submatrix_apply, id_eq, Matrix.neg_apply, Fintype.univ_unit, sum_singleton]
  have e : ∀ l, star (if l = k then (0 : Fin w → ℂ) i else N l i) *
      (if l = k then (0 : Fin w → ℂ) j else N l j) =
      star (N l i) * N l j - if l = k then star (N l i) * N l j else 0 := by
    intro l
    split_ifs <;> simp_all
  simp only [e, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true]
  ring

omit [Fintype ι] in
theorem det_submatrix_updateRow_zero (N : Matrix ι (Fin w) ℂ) (k : ι) (e : Fin w ↪ ι) :
    ((N.updateRow k 0).submatrix e id).det =
      if k ∈ Set.range e then 0 else (N.submatrix e id).det := by
  split_ifs with hk
  · obtain ⟨a, ha⟩ := hk
    refine det_eq_zero_of_row_eq_zero a fun b => ?_
    simp [ha]
  · congr 1
    ext a b
    have hne : e a ≠ k := fun h => hk ⟨a, h⟩
    simp [updateRow_ne hne]

theorem leverage (N : Matrix ι (Fin w) ℂ) (hN : N.rank = w) (k : ι) :
    (w.factorial : ℂ) * (Nᴴ * N).det * projOnto N k k =
      ∑ e : Fin w ↪ ι, if k ∈ Set.range e then (Complex.normSq (N.submatrix e id).det : ℂ)
        else 0 := by
  have hN' : N.rank = Fintype.card (Fin w) := by rw [hN, Fintype.card_fin]
  have hG := isUnit_det_gram N hN'
  set r := N.submatrix (fun _ : Unit => k) id with hr
  have hdet := det_add_mul (A := Nᴴ * N) rᴴ (-r) hG
  rw [← gram_updateRow_zero] at hdet
  have h1x1 : (1 + -r * (Nᴴ * N)⁻¹ * rᴴ).det = 1 - projOnto N k k := by
    rw [det_unique]
    simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.neg_mul, Matrix.neg_apply,
      projOnto, Matrix.mul_apply, hr, Matrix.submatrix_apply, id_eq, conjTranspose_apply]
    ring
  rw [h1x1] at hdet
  have hcb := factorial_mul_det_gram (N.updateRow k 0)
  rw [hdet] at hcb
  simp only [det_submatrix_updateRow_zero] at hcb
  have hall := factorial_mul_det_gram N
  have hsplit : ∑ e : Fin w ↪ ι, (Complex.normSq (N.submatrix e id).det : ℂ) =
      ∑ e : Fin w ↪ ι, (if k ∈ Set.range e then (Complex.normSq (N.submatrix e id).det : ℂ)
        else 0) +
      ∑ e : Fin w ↪ ι, ((Complex.normSq (if k ∈ Set.range e then 0 else
        (N.submatrix e id).det) : ℝ) : ℂ) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    split_ifs <;> simp
  rw [hsplit, ← hcb] at hall
  linear_combination hall

end Leverage

end

end B0174
