module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

@[expose] public section

namespace B0174

open Matrix Module

noncomputable section

variable (Ω : Type*) [Fintype Ω] [DecidableEq Ω]

def sumFunctional : EuclideanSpace ℂ Ω →ₗ[ℂ] ℂ where
  toFun f := ∑ x, f x
  map_add' f g := by simp [Finset.sum_add_distrib]
  map_smul' c f := by simp [Finset.mul_sum]

omit [Fintype Ω] [DecidableEq Ω] in
theorem euclidean_sum_apply {ι : Type*} (s : Finset ι) (v : ι → EuclideanSpace ℂ Ω) (x : Ω) :
    (∑ k ∈ s, v k) x = ∑ k ∈ s, v k x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, PiLp.add_apply, ih, Finset.sum_insert ha]

def allOnes : Matrix Ω Ω ℂ := Matrix.of fun _ _ => 1

theorem exists_orthonormal_sum_zero [Nonempty Ω] :
    ∃ U : Matrix Ω (Fin (Fintype.card Ω - 1)) ℂ, Uᴴ * U = 1 ∧
      U * Uᴴ = 1 - ((Fintype.card Ω : ℂ)⁻¹) • allOnes Ω ∧ ∀ k, ∑ x, U x k = 0 := by
  set φ := sumFunctional Ω with hφ
  obtain ⟨x₀⟩ := ‹Nonempty Ω›
  have hsurj : Function.Surjective φ := fun c =>
    ⟨WithLp.toLp 2 (Pi.single x₀ c), by simp [hφ, sumFunctional]⟩
  have hdim : finrank ℂ (LinearMap.ker φ) = Fintype.card Ω - 1 := by
    have h := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
      finrank_euclideanSpace] at h
    omega
  set b := (stdOrthonormalBasis ℂ (LinearMap.ker φ)).reindex (finCongr hdim) with hb
  have hmem : ∀ k, ∑ x, ((b k : LinearMap.ker φ) : EuclideanSpace ℂ Ω) x = 0 := by
    intro k
    have := (b k).2
    rw [LinearMap.mem_ker] at this
    simpa [hφ, sumFunctional] using this
  have hcard : (Fintype.card Ω : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨Matrix.of fun x k => ((b k : LinearMap.ker φ) : EuclideanSpace ℂ Ω) x, ?_, ?_, hmem⟩
  · ext k l
    have h := orthonormal_iff_ite.mp b.orthonormal k l
    rw [Submodule.coe_inner, PiLp.inner_apply] at h
    simp only [RCLike.inner_apply'] at h
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Matrix.of_apply]
    rw [← h]
    rfl
  · ext x y
    set c : ℂ := (Fintype.card Ω : ℂ)⁻¹ with hc
    set f : EuclideanSpace ℂ Ω := WithLp.toLp 2 fun z => (if z = y then 1 else 0) - c with hf
    have hfk : f ∈ LinearMap.ker φ := by
      rw [LinearMap.mem_ker]
      simp only [hφ, sumFunctional, LinearMap.coe_mk, AddHom.coe_mk, hf,
        Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, hc]
      rw [mul_inv_cancel₀ hcard, sub_self]
    have hrep := congrArg (fun w : LinearMap.ker φ => (w : EuclideanSpace ℂ Ω) x)
      (b.sum_repr' ⟨f, hfk⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, euclidean_sum_apply, PiLp.smul_apply,
      smul_eq_mul] at hrep
    have hin : ∀ k, inner ℂ (b k) (⟨f, hfk⟩ : LinearMap.ker φ) =
        (starRingEnd ℂ) (((b k : LinearMap.ker φ) : EuclideanSpace ℂ Ω) y) := by
      intro k
      rw [Submodule.coe_inner, PiLp.inner_apply]
      simp only [RCLike.inner_apply', hf, PiLp.toLp_apply, mul_sub, mul_ite, mul_one, mul_zero,
        Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.sum_mul,
        ← map_sum, hmem k, map_zero, zero_mul, sub_zero]
    simp only [hin] at hrep
    simp only [hf, PiLp.toLp_apply] at hrep
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.one_apply,
      Matrix.smul_apply, allOnes, Matrix.of_apply, smul_eq_mul, mul_one]
    rw [← hrep]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm]
    rfl

end

end B0174
