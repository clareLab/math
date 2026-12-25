module

public import B0060.Basic.Models
public import B0127.Ultraproduct.Algebra
public import B0127.Ultraproduct.FiniteDimensional
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Reindex

@[expose] public section

namespace B0127

open Statements B0060.Statements B0060 Filter Topology
open scoped ComplexOrder Kronecker

universe u v w

section Kronecker

variable (m k : ℕ)

noncomputable def kronLeftAlgHom :
    Matrix (Fin m) (Fin m) ℂ →ₐ[ℂ] Matrix (Fin m × Fin k) (Fin m × Fin k) ℂ where
  toFun X := X ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)
  map_one' := Matrix.one_kronecker_one
  map_mul' X Y := by rw [← Matrix.mul_kronecker_mul, one_mul]
  map_zero' := Matrix.zero_kronecker _
  map_add' X Y := Matrix.add_kronecker _ _ _
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, Matrix.smul_kronecker,
      Matrix.one_kronecker_one]

noncomputable def kronRightAlgHom :
    Matrix (Fin k) (Fin k) ℂ →ₐ[ℂ] Matrix (Fin m × Fin k) (Fin m × Fin k) ℂ where
  toFun Y := (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ Y
  map_one' := Matrix.one_kronecker_one
  map_mul' X Y := by rw [← Matrix.mul_kronecker_mul, one_mul]
  map_zero' := Matrix.kronecker_zero _
  map_add' X Y := Matrix.kronecker_add _ _ _
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, Matrix.kronecker_smul,
      Matrix.one_kronecker_one]

theorem reindex_kronecker_one_conjTranspose (M : Matrix (Fin m) (Fin m) ℂ) :
    Matrix.reindex finProdFinEquiv finProdFinEquiv
        (M.conjTranspose ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) =
      (Matrix.reindex finProdFinEquiv finProdFinEquiv
        (M ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ))).conjTranspose := by
  rw [Matrix.conjTranspose_reindex, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]

theorem reindex_one_kronecker_conjTranspose (N : Matrix (Fin k) (Fin k) ℂ) :
    Matrix.reindex finProdFinEquiv finProdFinEquiv
        ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ N.conjTranspose) =
      (Matrix.reindex finProdFinEquiv finProdFinEquiv
        ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ N)).conjTranspose := by
  rw [Matrix.conjTranspose_reindex, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]

theorem kronecker_one_commute (M : Matrix (Fin m) (Fin m) ℂ) (N : Matrix (Fin k) (Fin k) ℂ) :
    M ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ) * (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ N =
      (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ N * M ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ) := by
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, mul_one, one_mul, one_mul, mul_one]

noncomputable def kronLeft : Mat m →⋆ₐ[ℂ] Mat (m * k) where
  toAlgHom := ((Matrix.reindexAlgEquiv ℂ ℂ finProdFinEquiv).toAlgHom.comp
    (kronLeftAlgHom m k) : Matrix (Fin m) (Fin m) ℂ →ₐ[ℂ] Matrix (Fin (m * k)) (Fin (m * k)) ℂ)
  map_star' X := reindex_kronecker_one_conjTranspose m k X

noncomputable def kronRight : Mat k →⋆ₐ[ℂ] Mat (m * k) where
  toAlgHom := ((Matrix.reindexAlgEquiv ℂ ℂ finProdFinEquiv).toAlgHom.comp
    (kronRightAlgHom m k) : Matrix (Fin k) (Fin k) ℂ →ₐ[ℂ] Matrix (Fin (m * k)) (Fin (m * k)) ℂ)
  map_star' Y := reindex_one_kronecker_conjTranspose m k Y

theorem kronLeft_commute (X : Mat m) (Y : Mat k) :
    Commute (kronLeft m k X) (kronRight m k Y) := by
  have h := congrArg (Matrix.reindexAlgEquiv ℂ ℂ finProdFinEquiv) (kronecker_one_commute m k X Y)
  rw [map_mul, map_mul] at h
  exact h

theorem trace_reindex_eq {n p : Type*} [Fintype n] [Fintype p] (e : n ≃ p)
    (M : Matrix n n ℂ) : Matrix.trace (Matrix.reindex e e M) = Matrix.trace M := by
  simp only [Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e.symm (fun i => M i i)

theorem trace_reindex_kronecker_one (W : Matrix (Fin m) (Fin m) ℂ) :
    Matrix.trace (Matrix.reindex finProdFinEquiv finProdFinEquiv
      (W ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ))) = Matrix.trace W * k := by
  rw [trace_reindex_eq, Matrix.trace_kronecker, Matrix.trace_one, Fintype.card_fin]

theorem trace_reindex_one_kronecker (W : Matrix (Fin k) (Fin k) ℂ) :
    Matrix.trace (Matrix.reindex finProdFinEquiv finProdFinEquiv
      ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ W)) = m * Matrix.trace W := by
  rw [trace_reindex_eq, Matrix.trace_kronecker, Matrix.trace_one, Fintype.card_fin]

theorem hsNormSq_kronLeft (hk : k ≠ 0) (X : Mat m) : hsNormSq (kronLeft m k X) = hsNormSq X := by
  have h1 : star (kronLeft m k X) * kronLeft m k X = kronLeft m k (star X * X) := by
    rw [map_mul, map_star]
  have h2 : Matrix.trace (show Matrix (Fin (m * k)) (Fin (m * k)) ℂ from
      kronLeft m k (star X * X)) =
        Matrix.trace (show Matrix (Fin m) (Fin m) ℂ from star X * X) * k :=
    trace_reindex_kronecker_one m k (star X * X)
  rw [hsNormSq, hsNormSq, h1, h2, Nat.cast_mul]
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  rw [show ((k : ℂ)) = ((k : ℝ) : ℂ) by norm_cast, Complex.re_mul_ofReal, mul_div_mul_right _ _ hk']

theorem hsNormSq_kronRight (hm : m ≠ 0) (Y : Mat k) :
    hsNormSq (kronRight m k Y) = hsNormSq Y := by
  have h1 : star (kronRight m k Y) * kronRight m k Y = kronRight m k (star Y * Y) := by
    rw [map_mul, map_star]
  have h2 : Matrix.trace (show Matrix (Fin (m * k)) (Fin (m * k)) ℂ from
      kronRight m k (star Y * Y)) =
        m * Matrix.trace (show Matrix (Fin k) (Fin k) ℂ from star Y * Y) :=
    trace_reindex_one_kronecker m k (star Y * Y)
  rw [hsNormSq, hsNormSq, h1, h2, Nat.cast_mul]
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  rw [show ((m : ℂ)) = ((m : ℝ) : ℂ) by norm_cast, Complex.re_ofReal_mul,
    mul_div_mul_left _ _ hm']

end Kronecker

section Product

variable {ι : Type w} {κ : Type w} (U : Ultrafilter ι) (V : Ultrafilter κ)

noncomputable def prodUltrafilter : Ultrafilter (ι × κ) :=
  Ultrafilter.of ((U : Filter ι) ×ˢ (V : Filter κ))

variable {U V}

theorem tendsto_comp_fst {g : ι → ℝ} {l : Filter ℝ} (hg : Tendsto g (U : Filter ι) l) :
    Tendsto (fun p : ι × κ => g p.1) (prodUltrafilter U V : Filter (ι × κ)) l :=
  (hg.comp tendsto_fst).mono_left (Ultrafilter.of_le _)

theorem tendsto_comp_snd {g : κ → ℝ} {l : Filter ℝ} (hg : Tendsto g (V : Filter κ) l) :
    Tendsto (fun p : ι × κ => g p.2) (prodUltrafilter U V : Filter (ι × κ)) l :=
  (hg.comp tendsto_snd).mono_left (Ultrafilter.of_le _)

variable {d : ι → ℕ} {e : κ → ℕ}

theorem isNullAlong_kronLeft (he : ∀ j, e j ≠ 0) {x : (i : ι) → Mat (d i)}
    (hx : IsNullAlong U d x) :
    IsNullAlong (prodUltrafilter U V) (fun p => d p.1 * e p.2)
      (fun p => kronLeft (d p.1) (e p.2) (x p.1)) := by
  rw [isNullAlong_iff]
  refine (tendsto_comp_fst (V := V) ((isNullAlong_iff _).mp hx)).congr fun p => ?_
  exact (hsNormSq_kronLeft _ _ (he p.2) (x p.1)).symm

theorem isNullAlong_kronRight (hd : ∀ i, d i ≠ 0) {y : (j : κ) → Mat (e j)}
    (hy : IsNullAlong V e y) :
    IsNullAlong (prodUltrafilter U V) (fun p => d p.1 * e p.2)
      (fun p => kronRight (d p.1) (e p.2) (y p.2)) := by
  rw [isNullAlong_iff]
  refine (tendsto_comp_snd (U := U) ((isNullAlong_iff _).mp hy)).congr fun p => ?_
  exact (hsNormSq_kronRight _ _ (hd p.1) (y p.2)).symm

end Product

section Copies

variable {𝒜 : Type u} {ℬ : Type v} [CStarAlgebra 𝒜] [CStarAlgebra ℬ]

theorem isBoundedFamily_kron {ι : Type w} {d e : ι → ℕ} (F : ∀ i, Mat (d i) →⋆ₐ[ℂ] Mat (e i))
    {x : (i : ι) → Mat (d i)} (hx : IsBoundedFamily x) :
    IsBoundedFamily (fun i => F i (x i)) := by
  obtain ⟨C, hC⟩ := hx
  exact ⟨C, fun i => (NonUnitalStarAlgHom.norm_apply_le (F i) (x i)).trans (hC i)⟩

noncomputable def UltraproductHom.kronLeftHom (φ : UltraproductHom.{u, w} 𝒜)
    (ψ : UltraproductHom.{v, w} ℬ) : UltraproductHom.{u, w} 𝒜 where
  ι := φ.ι × ψ.ι
  U := prodUltrafilter φ.U ψ.U
  d p := φ.d p.1 * ψ.d p.2
  f a p := kronLeft (φ.d p.1) (ψ.d p.2) (φ.f a p.1)
  pos p := Nat.mul_pos (φ.pos p.1) (ψ.pos p.2)
  bdd a := by
    obtain ⟨C, hC⟩ := φ.bdd a
    exact ⟨C, fun p => (NonUnitalStarAlgHom.norm_apply_le _ _).trans (hC p.1)⟩
  map_one := by
    refine (isNullAlong_kronLeft (V := ψ.U) (fun j => (ψ.pos j).ne') φ.map_one).congr
      (Eventually.of_forall fun p => ?_)
    simp only [Pi.sub_apply, Pi.one_apply, _root_.map_sub, _root_.map_one]
  map_add a b := by
    refine (isNullAlong_kronLeft (V := ψ.U) (fun j => (ψ.pos j).ne') (φ.map_add a b)).congr
      (Eventually.of_forall fun p => ?_)
    simp only [Pi.sub_apply, Pi.add_apply, _root_.map_sub, _root_.map_add]
  map_smul c a := by
    refine (isNullAlong_kronLeft (V := ψ.U) (fun j => (ψ.pos j).ne') (φ.map_smul c a)).congr
      (Eventually.of_forall fun p => ?_)
    simp only [Pi.sub_apply, Pi.smul_apply, _root_.map_sub, _root_.map_smul]
  map_mul a b := by
    refine (isNullAlong_kronLeft (V := ψ.U) (fun j => (ψ.pos j).ne') (φ.map_mul a b)).congr
      (Eventually.of_forall fun p => ?_)
    simp only [Pi.sub_apply, Pi.mul_apply, _root_.map_sub, _root_.map_mul]
  map_star a := by
    refine (isNullAlong_kronLeft (V := ψ.U) (fun j => (ψ.pos j).ne') (φ.map_star a)).congr
      (Eventually.of_forall fun p => ?_)
    simp only [Pi.sub_apply, Pi.star_apply, _root_.map_sub, StarHomClass.map_star]

noncomputable def UltraproductHom.kronRightHom (φ : UltraproductHom.{u, w} 𝒜)
    (ψ : UltraproductHom.{v, w} ℬ) : UltraproductHom.{v, w} ℬ where
  ι := φ.ι × ψ.ι
  U := prodUltrafilter φ.U ψ.U
  d p := φ.d p.1 * ψ.d p.2
  f b p := kronRight (φ.d p.1) (ψ.d p.2) (ψ.f b p.2)
  pos p := Nat.mul_pos (φ.pos p.1) (ψ.pos p.2)
  bdd b := by
    obtain ⟨C, hC⟩ := ψ.bdd b
    exact ⟨C, fun p => (NonUnitalStarAlgHom.norm_apply_le _ _).trans (hC p.2)⟩
  map_one := by
    refine (isNullAlong_kronRight (U := φ.U) (fun i => (φ.pos i).ne') ψ.map_one).congr
      (Eventually.of_forall fun p => ?_)
    simp only [Pi.sub_apply, Pi.one_apply, _root_.map_sub, _root_.map_one]
  map_add a b := by
    refine (isNullAlong_kronRight (U := φ.U) (fun i => (φ.pos i).ne') (ψ.map_add a b)).congr
      (Eventually.of_forall fun p => ?_)
    simp only [Pi.sub_apply, Pi.add_apply, _root_.map_sub, _root_.map_add]
  map_smul c a := by
    refine (isNullAlong_kronRight (U := φ.U) (fun i => (φ.pos i).ne') (ψ.map_smul c a)).congr
      (Eventually.of_forall fun p => ?_)
    simp only [Pi.sub_apply, Pi.smul_apply, _root_.map_sub, _root_.map_smul]
  map_mul a b := by
    refine (isNullAlong_kronRight (U := φ.U) (fun i => (φ.pos i).ne') (ψ.map_mul a b)).congr
      (Eventually.of_forall fun p => ?_)
    simp only [Pi.sub_apply, Pi.mul_apply, _root_.map_sub, _root_.map_mul]
  map_star a := by
    refine (isNullAlong_kronRight (U := φ.U) (fun i => (φ.pos i).ne') (ψ.map_star a)).congr
      (Eventually.of_forall fun p => ?_)
    simp only [Pi.sub_apply, Pi.star_apply, _root_.map_sub, StarHomClass.map_star]

theorem exists_commCopies_of_ultraproductHom (φ : UltraproductHom.{u, w} 𝒜)
    (ψ : UltraproductHom.{v, w} ℬ) :
    ∃ (𝒞 : Type w) (_ : CStarAlgebra 𝒞) (ι : 𝒜 →⋆ₐ[ℂ] 𝒞) (ι' : ℬ →⋆ₐ[ℂ] 𝒞),
      qaModel 𝒞 ∧ ∀ a b, Commute (ι a) (ι' b) := by
  let φ' := φ.kronLeftHom ψ
  let ψ' := φ.kronRightHom ψ
  let κ := linftyCoordinateMap φ'.d
  let F : 𝒜 →⋆ₐ[ℂ] κ.Ultraproduct φ'.U := φ'.toUltraproduct κ
  let G : ℬ →⋆ₐ[ℂ] κ.Ultraproduct φ'.U := ψ'.toUltraproduct κ
  refine ⟨κ.Ultraproduct φ'.U, inferInstance, F, G, κ.ultraproduct_qaModel φ'.U,
    fun a b => ?_⟩
  change κ.proj φ'.U (φ'.preimage κ a) * κ.proj φ'.U (ψ'.preimage κ b) =
    κ.proj φ'.U (ψ'.preimage κ b) * κ.proj φ'.U (φ'.preimage κ a)
  rw [← map_mul, ← map_mul, κ.proj_eq_iff, map_mul, map_mul, φ'.hom_preimage κ]
  have hb : κ.hom (ψ'.preimage κ b) = ψ'.f b := ψ'.hom_preimage κ b
  rw [hb]
  refine isNullAlong_of_eq_zero fun p => ?_
  exact sub_eq_zero.mpr (kronLeft_commute _ _ (φ.f a p.1) (ψ.f b p.2))

end Copies

end B0127
