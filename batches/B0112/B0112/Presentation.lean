module

public import B0112.Linear.Evaluation
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.Group.Submonoid.BigOperators
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.RingTheory.Congruence.Basic
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.TwoSidedIdeal.Operations

@[expose] public section

namespace B0112

open MvPolynomial

variable {F : Type*} [Field F]

theorem pairwise_commute_of_mul_comm {A : Type*} [Semiring A] (a b : A) (h : a * b = b * a) :
    ({a, b} : Set A).Pairwise Commute := by
  intro x hx y hy _
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact Commute.refl _
  · exact h
  · exact h.symm
  · exact Commute.refl _

open IsMulCommutative in
noncomputable def pairHom {A : Type*} [Ring A] [Algebra F A] (a b : A) (h : a * b = b * a) :
    MvPolynomial (Fin 2) F →ₐ[F] A :=
  haveI := Algebra.isMulCommutative_adjoin F (pairwise_commute_of_mul_comm a b h)
  (Algebra.adjoin F ({a, b} : Set A)).val.comp
    (MvPolynomial.aeval fun i => (⟨![a, b] i, Algebra.subset_adjoin (by
      fin_cases i <;> simp)⟩ : Algebra.adjoin F ({a, b} : Set A)))

theorem pairHom_X_zero {A : Type*} [Ring A] [Algebra F A] (a b : A) (h : a * b = b * a) :
    pairHom a b h (X 0 : MvPolynomial (Fin 2) F) = a := by
  simp [pairHom]

theorem pairHom_X_one {A : Type*} [Ring A] [Algebra F A] (a b : A) (h : a * b = b * a) :
    pairHom a b h (X 1 : MvPolynomial (Fin 2) F) = b := by
  simp [pairHom]

variable (F) in
def commutatorOfGenerators : FreeAlgebra F (Fin 2) :=
  FreeAlgebra.ι F 0 * FreeAlgebra.ι F 1 - FreeAlgebra.ι F 1 * FreeAlgebra.ι F 0

noncomputable def orderedLift (f : MvPolynomial (Fin 2) F) : FreeAlgebra F (Fin 2) :=
  ∑ σ ∈ f.support, f.coeff σ • (FreeAlgebra.ι F 0 ^ σ 0 * FreeAlgebra.ι F 1 ^ σ 1)

noncomputable def canonicalMap (I : Ideal (MvPolynomial (Fin 2) F)) :
    FreeAlgebra F (Fin 2) →ₐ[F] MvPolynomial (Fin 2) F ⧸ I :=
  (Ideal.Quotient.mkₐ F I).comp (FreeAlgebra.lift F fun i => X i)

noncomputable def canonicalRelations {s : ℕ} (f : Fin s → MvPolynomial (Fin 2) F) :
    Fin (s + 1) → FreeAlgebra F (Fin 2) :=
  Matrix.vecCons (commutatorOfGenerators F) fun j => orderedLift (f j)

theorem lift_orderedLift {A : Type*} [Semiring A] [Algebra F A] (x : Fin 2 → A)
    (f : MvPolynomial (Fin 2) F) :
    FreeAlgebra.lift F x (orderedLift f) =
      ∑ σ ∈ f.support, f.coeff σ • (x 0 ^ σ 0 * x 1 ^ σ 1) := by
  simp [orderedLift, map_sum, map_smul, map_mul, map_pow, FreeAlgebra.lift_ι_apply]

theorem lift_commutatorOfGenerators {A : Type*} [Ring A] [Algebra F A] (x : Fin 2 → A) :
    FreeAlgebra.lift F x (commutatorOfGenerators F) = x 0 * x 1 - x 1 * x 0 := by
  simp [commutatorOfGenerators]

theorem lift_X_orderedLift (f : MvPolynomial (Fin 2) F) :
    FreeAlgebra.lift F (fun i => X i) (orderedLift f) = f := by
  rw [lift_orderedLift]
  conv_rhs => rw [f.as_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [MvPolynomial.monomial_eq, MvPolynomial.smul_eq_C_mul,
    Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two]

theorem lift_orderedLift_matrix {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n F) (f : MvPolynomial (Fin 2) F) :
    FreeAlgebra.lift F ![A, B] (orderedLift f) = orderedEval f A B := by
  rw [lift_orderedLift]
  rfl

theorem canonicalMap_surjective (I : Ideal (MvPolynomial (Fin 2) F)) :
    Function.Surjective (canonicalMap I) := by
  intro r
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
  refine ⟨orderedLift p, ?_⟩
  rw [canonicalMap, AlgHom.comp_apply, lift_X_orderedLift, Ideal.Quotient.mkₐ_eq_mk]

theorem mem_span_commutator_of_lift_eq_zero {a : FreeAlgebra F (Fin 2)}
    (ha : FreeAlgebra.lift F (fun i => (X i : MvPolynomial (Fin 2) F)) a = 0) :
    a ∈ TwoSidedIdeal.span {commutatorOfGenerators F} := by
  set c := TwoSidedIdeal.span ({commutatorOfGenerators F} : Set (FreeAlgebra F (Fin 2)))
  let q : FreeAlgebra F (Fin 2) →ₐ[F] c.ringCon.Quotient := c.ringCon.mkₐ F
  have hq : ∀ x, q x = 0 ↔ x ∈ c := fun x => by
    change ((x : c.ringCon.Quotient) = ((0 : FreeAlgebra F (Fin 2)) : c.ringCon.Quotient)) ↔ _
    rw [RingCon.eq, TwoSidedIdeal.rel_iff, sub_zero]
  have hcomm : q (FreeAlgebra.ι F 0) * q (FreeAlgebra.ι F 1) =
      q (FreeAlgebra.ι F 1) * q (FreeAlgebra.ι F 0) := by
    rw [← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub, hq]
    exact TwoSidedIdeal.subset_span rfl
  let ψ := pairHom (F := F) _ _ hcomm
  have hψ : ψ.comp (FreeAlgebra.lift F fun i => X i) = q := by
    refine FreeAlgebra.hom_ext (funext fun i => ?_)
    fin_cases i
    · simp [ψ, pairHom_X_zero]
    · simp [ψ, pairHom_X_one]
  rw [← hq, ← hψ, AlgHom.comp_apply, ha, map_zero]

theorem canonicalMap_eq_zero_iff {s : ℕ} (f : Fin s → MvPolynomial (Fin 2) F)
    (I : Ideal (MvPolynomial (Fin 2) F)) (hI : Ideal.span (Set.range f) = I)
    (a : FreeAlgebra F (Fin 2)) :
    canonicalMap I a = 0 ↔ a ∈ TwoSidedIdeal.span (Set.range (canonicalRelations f)) := by
  constructor
  · intro ha
    have h₁ : FreeAlgebra.lift F (fun i => X i) a ∈ I := by
      exact Ideal.Quotient.eq_zero_iff_mem.1 ha
    rw [← hI] at h₁
    obtain ⟨g, hg⟩ := Ideal.mem_span_range_iff_exists_fun.1 h₁
    set b : FreeAlgebra F (Fin 2) := a - ∑ j : Fin s, orderedLift (g j) * orderedLift (f j)
      with hb
    have hb₀ : FreeAlgebra.lift F (fun i => (X i : MvPolynomial (Fin 2) F)) b = 0 := by
      simp only [b, map_sub, map_sum, map_mul, lift_X_orderedLift, hg, sub_self]
    have hb₁ : b ∈ TwoSidedIdeal.span (Set.range (canonicalRelations f)) := by
      refine TwoSidedIdeal.span_mono ?_ (mem_span_commutator_of_lift_eq_zero hb₀)
      rintro _ rfl
      exact ⟨0, rfl⟩
    have hsum : ∑ j, orderedLift (g j) * orderedLift (f j) ∈
        TwoSidedIdeal.span (Set.range (canonicalRelations f)) := by
      refine sum_mem fun j _ => TwoSidedIdeal.mul_mem_left _ _ _ ?_
      exact TwoSidedIdeal.subset_span ⟨j.succ, rfl⟩
    have e : a = b + ∑ j, orderedLift (g j) * orderedLift (f j) := by
      rw [hb]
      abel
    rw [e]
    exact add_mem hb₁ hsum
  · intro ha
    have hle : TwoSidedIdeal.span (Set.range (canonicalRelations f)) ≤
        TwoSidedIdeal.ker (canonicalMap I) := by
      rw [TwoSidedIdeal.span_le]
      rintro _ ⟨j, rfl⟩
      rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker]
      refine Fin.cases ?_ (fun j => ?_) j
      · simp [canonicalRelations, canonicalMap, commutatorOfGenerators, mul_comm]
      · simp only [canonicalRelations, Matrix.cons_val_succ, canonicalMap, AlgHom.comp_apply,
          lift_X_orderedLift, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
        rw [← hI]
        exact Ideal.subset_span ⟨j, rfl⟩
    exact (TwoSidedIdeal.mem_ker _).1 (hle ha)

theorem exists_fin_generators (I : Ideal (MvPolynomial (Fin 2) F)) :
    ∃ (s : ℕ) (f : Fin s → MvPolynomial (Fin 2) F), Ideal.span (Set.range f) = I :=
  Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian I)

end B0112
