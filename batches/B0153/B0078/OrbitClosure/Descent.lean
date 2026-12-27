module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal

@[expose] public section

open Module MvPolynomial

namespace B0078

noncomputable section

namespace OrbitClosure

variable {K F : Type*} [Field K] [Field F] [Infinite K] (τ : K →+* F) {d₀ d₁ : ℕ}

theorem exists_inv_solution (y m' : Fin 3 → Matrix (Fin d₁) (Fin d₀) K)
    (A : Matrix (Fin d₀) (Fin d₀) F) (B : Matrix (Fin d₁) (Fin d₁) F) (hA : A.det ≠ 0)
    (hB : B.det ≠ 0) (h : ∀ j, (y j).map τ * A = B * (m' j).map τ) :
    ∃ (X : Matrix (Fin d₀) (Fin d₀) K) (Y : Matrix (Fin d₁) (Fin d₁) K),
      X.det ≠ 0 ∧ Y.det ≠ 0 ∧ ∀ j, y j * X = Y * m' j := by
  classical
  let : Algebra K F := τ.toAlgebra
  have hτ : ∀ k : K, algebraMap K F k = τ k := fun _ => rfl
  set s : Set F := Set.range (fun ab : Fin d₀ × Fin d₀ => A ab.1 ab.2) ∪
    Set.range (fun ab : Fin d₁ × Fin d₁ => B ab.1 ab.2) with hs
  set V : Submodule K F := Submodule.span K s
  have : FiniteDimensional K V :=
    FiniteDimensional.span_of_finite K ((Set.finite_range _).union (Set.finite_range _))
  set e := Module.finBasis K V
  have hAmem : ∀ a b, A a b ∈ V := fun a b => Submodule.subset_span (Or.inl ⟨(a, b), rfl⟩)
  have hBmem : ∀ a b, B a b ∈ V := fun a b => Submodule.subset_span (Or.inr ⟨(a, b), rfl⟩)
  let XA : Fin (finrank K V) → Matrix (Fin d₀) (Fin d₀) K :=
    fun k => Matrix.of fun a b => e.repr ⟨A a b, hAmem a b⟩ k
  let YB : Fin (finrank K V) → Matrix (Fin d₁) (Fin d₁) K :=
    fun k => Matrix.of fun a b => e.repr ⟨B a b, hBmem a b⟩ k
  have hexp : ∀ x : V, (x : F) = ∑ k, (e k : F) * τ (e.repr x k) := by
    intro x
    conv_lhs => rw [← e.sum_repr x]
    rw [Submodule.coe_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Submodule.coe_smul, Algebra.smul_def, hτ, mul_comm]
  have hAsum : A = ∑ k, (e k : F) • (XA k).map τ := by
    ext a b
    rw [Matrix.sum_apply]
    exact hexp ⟨A a b, hAmem a b⟩
  have hBsum : B = ∑ k, (e k : F) • (YB k).map τ := by
    ext a b
    rw [Matrix.sum_apply]
    exact hexp ⟨B a b, hBmem a b⟩
  have hD : ∀ j r c, ∑ k, (e k : F) * τ ((y j * XA k - YB k * m' j) r c) = 0 := by
    intro j r c
    have := congrFun (congrFun (h j) r) c
    rw [hAsum, hBsum, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply, Matrix.sum_apply,
      ← sub_eq_zero, ← Finset.sum_sub_distrib] at this
    rw [← this]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul,
      smul_eq_mul, ← Matrix.map_mul, ← Matrix.map_mul, Matrix.map_apply, Matrix.map_apply,
      Matrix.sub_apply, map_sub, mul_sub]
  have hcoef : ∀ j k, y j * XA k = YB k * m' j := by
    intro j k
    ext r c
    rw [← sub_eq_zero, ← Matrix.sub_apply]
    refine Fintype.linearIndependent_iff.mp e.linearIndependent
      (fun k => (y j * XA k - YB k * m' j) r c) ?_ k
    apply Subtype.ext
    rw [Submodule.coe_sum, Submodule.coe_zero, ← hD j r c]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Submodule.coe_smul, Algebra.smul_def, hτ, mul_comm]
  let MX : Matrix (Fin d₀) (Fin d₀) (MvPolynomial (Fin (finrank K V)) K) :=
    ∑ k, (X k : MvPolynomial (Fin (finrank K V)) K) • (XA k).map C
  let MY : Matrix (Fin d₁) (Fin d₁) (MvPolynomial (Fin (finrank K V)) K) :=
    ∑ k, (X k : MvPolynomial (Fin (finrank K V)) K) • (YB k).map C
  have hMXF : MX.map (aeval fun k => (e k : F)) = A := by
    ext a b
    simp only [MX, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum,
      map_mul, aeval_X, aeval_C, hτ, Matrix.of_apply, XA]
    exact (hexp ⟨A a b, hAmem a b⟩).symm
  have hMYF : MY.map (aeval fun k => (e k : F)) = B := by
    ext a b
    simp only [MY, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum,
      map_mul, aeval_X, aeval_C, hτ, Matrix.of_apply, YB]
    exact (hexp ⟨B a b, hBmem a b⟩).symm
  have hMXK : ∀ z : Fin (finrank K V) → K, MX.map (eval z) = ∑ k, z k • XA k := by
    intro z
    ext a b
    simp only [MX, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum,
      map_mul, eval_X, eval_C]
  have hMYK : ∀ z : Fin (finrank K V) → K, MY.map (eval z) = ∑ k, z k • YB k := by
    intro z
    ext a b
    simp only [MY, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum,
      map_mul, eval_X, eval_C]
  have hQ : aeval (fun k => (e k : F)) (MX.det * MY.det) = A.det * B.det := by
    rw [map_mul, AlgHom.map_det, AlgHom.map_det, AlgHom.mapMatrix_apply, AlgHom.mapMatrix_apply,
      hMXF, hMYF]
  have hQ0 : MX.det * MY.det ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hQ
    exact mul_ne_zero hA hB hQ.symm
  obtain ⟨z, hz⟩ : ∃ z : Fin (finrank K V) → K, eval z (MX.det * MY.det) ≠ 0 := by
    by_contra hz
    push Not at hz
    exact hQ0 (MvPolynomial.funext fun z => by rw [hz z, map_zero])
  refine ⟨∑ k, z k • XA k, ∑ k, z k • YB k, ?_, ?_, fun j => ?_⟩
  · intro h0
    apply hz
    rw [map_mul, RingHom.map_det, RingHom.mapMatrix_apply, hMXK z, h0, zero_mul]
  · intro h0
    apply hz
    rw [map_mul, RingHom.map_det (eval z) MY, RingHom.mapMatrix_apply, hMYK z, h0, mul_zero]
  · rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, hcoef j k]

end OrbitClosure

end

end B0078
