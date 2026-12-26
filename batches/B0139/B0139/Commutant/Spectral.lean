module

public import B0139.Commutant.Gram
public import Mathlib.Analysis.InnerProductSpace.Spectrum

@[expose] public section

namespace B0139

open Module Finset LinearMap
open scoped ComplexConjugate

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {N : ℕ}

omit [FiniteDimensional ℂ V] in
theorem eq_of_inner_basis (ψ : OrthonormalBasis (Fin N) ℂ V) {u v : V}
    (h : ∀ k, inner ℂ (ψ k) u = inner ℂ (ψ k) v) : u = v := by
  rw [← ψ.sum_repr' u, ← ψ.sum_repr' v]
  simp_rw [h]

omit [FiniteDimensional ℂ V] in
theorem inner_basis_eq_ite (ψ : OrthonormalBasis (Fin N) ℂ V) (k i : Fin N) :
    inner ℂ (ψ k) (ψ i) = if k = i then 1 else 0 :=
  orthonormal_iff_ite.1 ψ.orthonormal k i

noncomputable def spectralScaling (ψ : OrthonormalBasis (Fin N) ℂ V) (c : Fin N → ℂ) :
    V →ₗ[ℂ] V :=
  ∑ i, c i • (LinearMap.toSpanSingleton ℂ V (ψ i) ∘ₗ innerₛₗ ℂ (ψ i))

omit [FiniteDimensional ℂ V] in
theorem spectralScaling_apply (ψ : OrthonormalBasis (Fin N) ℂ V) (c : Fin N → ℂ) (x : V) :
    spectralScaling ψ c x = ∑ i, (c i * inner ℂ (ψ i) x) • ψ i := by
  simp [spectralScaling, LinearMap.sum_apply, LinearMap.toSpanSingleton_apply, smul_smul]

omit [FiniteDimensional ℂ V] in
theorem inner_spectralScaling (ψ : OrthonormalBasis (Fin N) ℂ V) (c : Fin N → ℂ) (k : Fin N)
    (x : V) : inner ℂ (ψ k) (spectralScaling ψ c x) = c k * inner ℂ (ψ k) x := by
  rw [spectralScaling_apply, inner_sum]
  simp_rw [inner_smul_right, inner_basis_eq_ite]
  simp

omit [FiniteDimensional ℂ V] in
theorem spectralScaling_apply_basis (ψ : OrthonormalBasis (Fin N) ℂ V) (c : Fin N → ℂ)
    (k : Fin N) : spectralScaling ψ c (ψ k) = c k • ψ k := by
  refine eq_of_inner_basis ψ fun i => ?_
  rw [inner_spectralScaling, inner_smul_right, inner_basis_eq_ite]
  split_ifs with h
  · rw [h]
  · simp

omit [FiniteDimensional ℂ V] in
theorem inner_spectralScaling_spectralScaling (ψ : OrthonormalBasis (Fin N) ℂ V)
    (c : Fin N → ℂ) (x y : V) :
    inner ℂ (spectralScaling ψ c x) (spectralScaling ψ c y) =
      ∑ i, ((‖c i‖ ^ 2 : ℝ) : ℂ) * (conj (inner ℂ (ψ i) x) * inner ℂ (ψ i) y) := by
  rw [← ψ.sum_inner_mul_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← inner_conj_symm (spectralScaling ψ c x) (ψ i), inner_spectralScaling,
    inner_spectralScaling, map_mul]
  push_cast
  rw [show conj (c i) * conj (inner ℂ (ψ i) x) * (c i * inner ℂ (ψ i) y) =
    (conj (c i) * c i) * (conj (inner ℂ (ψ i) x) * inner ℂ (ψ i) y) by ring,
    Complex.conj_mul']

omit [FiniteDimensional ℂ V] in
theorem spectralScaling_comp (ψ : OrthonormalBasis (Fin N) ℂ V) (c c' : Fin N → ℂ) :
    spectralScaling ψ c ∘ₗ spectralScaling ψ c' = spectralScaling ψ (c * c') := by
  refine ψ.toBasis.ext fun k => ?_
  rw [OrthonormalBasis.coe_toBasis, LinearMap.comp_apply, spectralScaling_apply_basis,
    map_smul, spectralScaling_apply_basis, spectralScaling_apply_basis, smul_smul, Pi.mul_apply,
    mul_comm]

omit [FiniteDimensional ℂ V] in
theorem spectralScaling_one (ψ : OrthonormalBasis (Fin N) ℂ V) :
    spectralScaling ψ (fun _ => 1) = LinearMap.id := by
  refine ψ.toBasis.ext fun k => ?_
  rw [OrthonormalBasis.coe_toBasis, spectralScaling_apply_basis, one_smul, LinearMap.id_apply]

noncomputable def spectralScalingEquiv (ψ : OrthonormalBasis (Fin N) ℂ V) (c : Fin N → ℂ)
    (hc : ∀ i, c i ≠ 0) : V ≃ₗ[ℂ] V :=
  LinearEquiv.ofLinearMap (spectralScaling ψ c) (spectralScaling ψ c⁻¹)
    (by
      rw [spectralScaling_comp, ← spectralScaling_one ψ]
      congr 1
      funext i
      simp [hc i])
    (by
      rw [spectralScaling_comp, ← spectralScaling_one ψ]
      congr 1
      funext i
      simp [hc i])

omit [FiniteDimensional ℂ V] in
theorem spectralScalingEquiv_apply (ψ : OrthonormalBasis (Fin N) ℂ V) (c : Fin N → ℂ)
    (hc : ∀ i, c i ≠ 0) (x : V) : spectralScalingEquiv ψ c hc x = spectralScaling ψ c x := rfl

omit [FiniteDimensional ℂ V] in
theorem inner_eq_zero_of_commute {S A : V →ₗ[ℂ] V} (hS : S.IsSymmetric)
    (hA : ∀ v, S (A v) = A (S v)) {φ ψ : V} {μ ν : ℝ} (hφ : S φ = (μ : ℂ) • φ)
    (hψ : S ψ = (ν : ℂ) • ψ) (hne : μ ≠ ν) : inner ℂ φ (A ψ) = 0 := by
  have h1 : (μ : ℂ) * inner ℂ φ (A ψ) = (ν : ℂ) * inner ℂ φ (A ψ) := by
    calc (μ : ℂ) * inner ℂ φ (A ψ) = inner ℂ (S φ) (A ψ) := by
          rw [hφ, inner_smul_left, Complex.conj_ofReal]
      _ = inner ℂ φ (S (A ψ)) := hS φ (A ψ)
      _ = inner ℂ φ (A (S ψ)) := by rw [hA]
      _ = (ν : ℂ) * inner ℂ φ (A ψ) := by rw [hψ, map_smul, inner_smul_right]
  have h2 : ((μ : ℂ) - ν) * inner ℂ φ (A ψ) = 0 := by rw [sub_mul, h1, sub_self]
  rcases mul_eq_zero.1 h2 with h | h
  · exact absurd (by exact_mod_cast sub_eq_zero.1 h) hne
  · exact h

omit [FiniteDimensional ℂ V] in
theorem spectralScaling_commute {S A : V →ₗ[ℂ] V} (hS : S.IsSymmetric)
    (hA : ∀ v, S (A v) = A (S v)) (ψ : OrthonormalBasis (Fin N) ℂ V) (ν : Fin N → ℝ)
    (hψ : ∀ i, S (ψ i) = (ν i : ℂ) • ψ i) (c : Fin N → ℂ)
    (hc : ∀ i k, ν i = ν k → c i = c k) (v : V) :
    A (spectralScaling ψ c v) = spectralScaling ψ c (A v) := by
  have hb : ∀ i, A (spectralScaling ψ c (ψ i)) = spectralScaling ψ c (A (ψ i)) := by
    intro i
    refine eq_of_inner_basis ψ fun k => ?_
    rw [spectralScaling_apply_basis, map_smul, inner_smul_right, inner_spectralScaling]
    by_cases hik : ν i = ν k
    · rw [hc i k hik]
    · rw [inner_eq_zero_of_commute hS hA (hψ k) (hψ i) (Ne.symm hik), mul_zero, mul_zero]
  have e : A ∘ₗ spectralScaling ψ c = spectralScaling ψ c ∘ₗ A :=
    ψ.toBasis.ext fun i => by
      rw [OrthonormalBasis.coe_toBasis, LinearMap.comp_apply, LinearMap.comp_apply, hb i]
  exact LinearMap.congr_fun e v

end B0139
