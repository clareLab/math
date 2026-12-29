module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Jacobson.Ring

@[expose] public section

namespace B0174

open Matrix Module

noncomputable section

theorem exists_mul_eq_of_rank {K : Type*} [Field K] {M : ℕ} (D : Matrix (Fin M) (Fin M) K) :
    ∃ (P : Matrix (Fin M) (Fin D.rank) K) (Q : Matrix (Fin D.rank) (Fin M) K), D = P * Q := by
  set W := LinearMap.range D.mulVecLin with hW
  have hfr : finrank K W = D.rank := rfl
  let b := Module.finBasisOfFinrankEq K W hfr
  let w : Fin M → W := fun j => ⟨D.mulVecLin (Pi.single j 1), LinearMap.mem_range_self _ _⟩
  refine ⟨Matrix.of fun i k => (b k : Fin M → K) i, Matrix.of fun k j => b.repr (w j) k, ?_⟩
  ext i j
  have h : ∑ k, b.repr (w j) k * (b k : Fin M → K) i = (w j : Fin M → K) i := by
    conv_rhs => rw [← b.sum_repr (w j)]
    rw [Submodule.coe_sum, Finset.sum_apply]
    rfl
  simp only [Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_congr rfl fun k _ => mul_comm _ _, h]
  simp [w]

theorem exists_algHom_complex {F : Type*} [Field F] [CharZero F] (S : Finset F) :
    Nonempty (Algebra.adjoin ℚ (S : Set F) →ₐ[ℚ] ℂ) := by
  obtain ⟨𝔪, h𝔪⟩ := Ideal.exists_maximal (Algebra.adjoin ℚ (S : Set F))
  let := Ideal.Quotient.field 𝔪
  have : Algebra.FiniteType ℚ (Algebra.adjoin ℚ (S : Set F) ⧸ 𝔪) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℚ 𝔪) (Ideal.Quotient.mkₐ_surjective ℚ 𝔪)
  have : Module.Finite ℚ (Algebra.adjoin ℚ (S : Set F) ⧸ 𝔪) :=
    finite_of_finite_type_of_isJacobsonRing ℚ _
  exact ⟨(IsAlgClosed.lift (R := ℚ) (M := ℂ)).comp (Ideal.Quotient.mkₐ ℚ 𝔪)⟩

theorem exists_complex_commuting {F : Type*} [Field F] [CharZero F] {ι : Type*} [Fintype ι]
    {M : ℕ} (Z : ι → Matrix (Fin M) (Fin M) ℚ) (Z' : ι → Matrix (Fin M) (Fin M) F)
    (E : Set (ι × ι)) (hcomm : ∀ x ∈ E, Z' x.1 * Z' x.2 = Z' x.2 * Z' x.1) :
    ∃ Z'' : ι → Matrix (Fin M) (Fin M) ℂ, (∀ x ∈ E, Z'' x.1 * Z'' x.2 = Z'' x.2 * Z'' x.1) ∧
      ∀ i, ((Z i).map (algebraMap ℚ ℂ) - Z'' i).rank ≤
        ((Z i).map (algebraMap ℚ F) - Z' i).rank := by
  classical
  choose P Q hPQ using fun i => exists_mul_eq_of_rank ((Z i).map (algebraMap ℚ F) - Z' i)
  set S : Finset F := Finset.univ.biUnion fun i =>
    (Finset.univ.image fun x : Fin M × Fin M => Z' i x.1 x.2) ∪
      (Finset.univ.image fun x : Fin M × Fin _ => P i x.1 x.2) ∪
      (Finset.univ.image fun x : Fin _ × Fin M => Q i x.1 x.2) with hS
  set R := Algebra.adjoin ℚ (S : Set F) with hR
  have memZ : ∀ i a b, Z' i a b ∈ R := fun i a b => Algebra.subset_adjoin
    (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ (a, b))))⟩))
  have memP : ∀ i a b, P i a b ∈ R := fun i a b => Algebra.subset_adjoin
    (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (a, b))))⟩))
  have memQ : ∀ i a b, Q i a b ∈ R := fun i a b => Algebra.subset_adjoin
    (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ (a, b)))⟩))
  obtain ⟨σ⟩ := exists_algHom_complex S
  set ZR : ι → Matrix (Fin M) (Fin M) R := fun i => Matrix.of fun a b => ⟨Z' i a b, memZ i a b⟩
  set PR := fun i => (Matrix.of fun a b => (⟨P i a b, memP i a b⟩ : R) :
    Matrix (Fin M) (Fin _) R)
  set QR := fun i => (Matrix.of fun a b => (⟨Q i a b, memQ i a b⟩ : R) :
    Matrix (Fin _) (Fin M) R)
  have hinj : ∀ {m n : Type} (A B : Matrix m n R),
      A.map (algebraMap R F) = B.map (algebraMap R F) → A = B := by
    intro m n A B h
    ext a b
    have := congrFun (congrFun h a) b
    simp only [Matrix.map_apply] at this
    exact this
  have hcommR : ∀ x ∈ E, ZR x.1 * ZR x.2 = ZR x.2 * ZR x.1 := by
    intro x hx
    refine hinj _ _ ?_
    have e : ∀ k l, (ZR k * ZR l).map (algebraMap R F) = Z' k * Z' l := by
      intro k l
      ext a b
      simp [ZR, Matrix.mul_apply]
    rw [e, e, hcomm x hx]
  have hdiff : ∀ i, (Z i).map (algebraMap ℚ R) - ZR i = PR i * QR i := by
    intro i
    refine hinj _ _ ?_
    have e1 : ((Z i).map (algebraMap ℚ R) - ZR i).map (algebraMap R F) =
        (Z i).map (algebraMap ℚ F) - Z' i := by
      ext a b
      simp [ZR]
    have e2 : (PR i * QR i).map (algebraMap R F) = P i * Q i := by
      ext a b
      simp [PR, QR, Matrix.mul_apply]
    rw [e1, e2]
    exact hPQ i
  refine ⟨fun i => (ZR i).map σ, ?_, ?_⟩
  · intro x hx
    have e : ∀ k l, (ZR k).map σ * (ZR l).map σ = (ZR k * ZR l).map σ := by
      intro k l
      ext a b
      simp [Matrix.mul_apply]
    rw [e, e, hcommR x hx]
  · intro i
    have e : (Z i).map (algebraMap ℚ ℂ) - (ZR i).map σ = (PR i).map σ * (QR i).map σ := by
      have h := congrArg (fun A => A.map σ) (hdiff i)
      ext a b
      have h' := congrFun (congrFun h a) b
      have hc : ∀ q : ℚ, σ (algebraMap ℚ R q) = (q : ℂ) := fun q => by
        rw [AlgHom.commutes]
        simp
      simpa [Matrix.mul_apply, hc] using h'
    rw [e]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)

end

end B0174
