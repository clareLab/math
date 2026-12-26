module

public import B0139.Commutant.Expectation

@[expose] public section

namespace B0139

open Module Finset LinearMap
open scoped ComplexConjugate

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {h : ℕ}

theorem sum_eigenvalues_eq {S : V →ₗ[ℂ] V} (hS : S.IsSymmetric) :
    (∑ k, (hS.eigenvalues rfl k : ℂ)) = hilbertSchmidtInner LinearMap.id S := by
  rw [hilbertSchmidtInner_eq_sum (hS.eigenvectorBasis rfl)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [LinearMap.id_apply, hS.apply_eigenvectorBasis, inner_smul_right,
    inner_basis_eq_ite (hS.eigenvectorBasis rfl) k k, ite_eq_left rfl, mul_one]
  rfl

theorem sum_sq_eigenvalues_eq {S : V →ₗ[ℂ] V} (hS : S.IsSymmetric) :
    ∑ k, hS.eigenvalues rfl k ^ 2 = hilbertSchmidtNormSq S := by
  rw [hilbertSchmidtNormSq_eq_sum (hS.eigenvectorBasis rfl)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hS.apply_eigenvectorBasis, norm_smul, (hS.eigenvectorBasis rfl).orthonormal.1 k, mul_one,
    RCLike.norm_ofReal, sq_abs]

theorem sum_eigenvalues_mul_eq {S : V →ₗ[ℂ] V} (hS : S.IsSymmetric) (K : Submodule ℂ V) :
    ((∑ k, hS.eigenvalues rfl k * ∑ a,
        ‖inner ℂ (hS.eigenvectorBasis rfl k) ((stdOrthonormalBasis ℂ K a : K) : V)‖ ^ 2 : ℝ) : ℂ)
      = hilbertSchmidtInner S (projectionOnto K) := by
  rw [hilbertSchmidtInner_eq_sum (hS.eigenvectorBasis rfl), Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hS.apply_eigenvectorBasis, inner_smul_left, RCLike.conj_ofReal, inner_projectionOnto_self,
    norm_sq_projectionOnto_eq_sum]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [norm_inner_symm]

theorem exists_descent (U : Fin h → V ≃ₗᵢ[ℂ] V) {S : V →ₗ[ℂ] V} (hS : S.IsSymmetric)
    (hSc : IsCommuting U S) (K : Submodule ℂ V) (hK : 1 ≤ finrank ℂ K)
    (htr : hilbertSchmidtInner LinearMap.id S = 0)
    (hSP : hilbertSchmidtInner S (projectionOnto K) = (hilbertSchmidtNormSq S : ℂ))
    (hsw : hilbertSchmidtNormSq S ≤ finrank ℂ K) :
    ∃ E : V ≃ₗ[ℂ] V, (∀ j v, U j (E v) = E (U j v)) ∧
      (∀ u : Fin (finrank ℂ V) → V, gramDeterminant (fun i => E (u i)) = gramDeterminant u) ∧
      ∀ c : Fin (finrank ℂ K) → V, (∀ a, c a ∈ K) →
        gramDeterminant (fun a => E (c a)) ≤
          (1 - hilbertSchmidtNormSq S / (4 * (finrank ℂ K : ℝ) ^ 2)) * gramDeterminant c := by
  set ψ := hS.eigenvectorBasis rfl
  set ν := hS.eigenvalues rfl
  have hψ : ∀ i, S (ψ i) = (ν i : ℂ) • ψ i := fun i => hS.apply_eigenvectorBasis rfl i
  set cf : Fin (finrank ℂ V) → ℂ :=
    fun k => (Real.exp (-(ν k) / (4 * (finrank ℂ K : ℝ) ^ 2)) : ℂ)
  have hcf : ∀ k, cf k ≠ 0 := fun k => Complex.ofReal_ne_zero.2 (Real.exp_ne_zero _)
  refine ⟨spectralScalingEquiv ψ cf hcf, fun j v => ?_, fun u => ?_, fun c hc => ?_⟩
  · rw [spectralScalingEquiv_apply, spectralScalingEquiv_apply]
    exact spectralScaling_commute (A := (U j).toLinearEquiv.toLinearMap) hS
      (fun v => (hSc j v).symm) ψ ν hψ cf (fun i k hik => by simp only [cf, hik]) v
  · have htr' : ∑ k, ν k = 0 := by
      have := sum_eigenvalues_eq hS
      rw [htr] at this
      exact_mod_cast this
    have hprod : ∏ k, ‖cf k‖ ^ 2 = 1 := by
      have e : ∀ k, ‖cf k‖ ^ 2 = Real.exp ((-2 / (4 * (finrank ℂ K : ℝ) ^ 2)) * ν k) := by
        intro k
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), sq,
          ← Real.exp_add]
        congr 1
        ring
      simp_rw [e]
      rw [← Real.exp_sum, ← Finset.mul_sum, htr', mul_zero, Real.exp_zero]
    simp only [spectralScalingEquiv_apply]
    rw [gramDeterminant_eq_prod_mul (fun k => ψ k) (fun k => ‖cf k‖ ^ 2) _ u
        (fun a b => inner_spectralScaling_spectralScaling ψ cf (u a) (u b)),
      gramDeterminant_eq_prod_mul (fun k => ψ k) (fun _ => 1) u u
        (fun a b => inner_eq_sum_orthonormalBasis ψ (u a) (u b)), hprod]
    simp
  · set o := stdOrthonormalBasis ℂ K
    set A : Matrix (Fin (finrank ℂ K)) (Fin (finrank ℂ K)) ℂ :=
      Matrix.of fun b a => inner ℂ ((o b : K) : V) (c a)
    have hcexp : ∀ a, c a = ∑ b, A b a • ((o b : K) : V) := by
      intro a
      have h1 := o.sum_repr' (⟨c a, hc a⟩ : K)
      have h2 : ((∑ b, inner ℂ (o b) (⟨c a, hc a⟩ : K) • o b : K) : V) = c a := by rw [h1]
      rw [Submodule.coe_sum] at h2
      simp only [Submodule.coe_smul, Submodule.coe_inner] at h2
      rw [← h2]
      rfl
    have hEc : (fun a => spectralScalingEquiv ψ cf hcf (c a)) =
        fun a => ∑ b, A b a • spectralScaling ψ cf ((o b : K) : V) := by
      funext a
      rw [spectralScalingEquiv_apply, hcexp a, map_sum]
      simp only [map_smul]
    have hc' : c = fun a => ∑ b, A b a • ((o b : K) : V) := funext hcexp
    have ho : Orthonormal ℂ (fun b => ((o b : K) : V)) :=
      o.orthonormal.comp_linearIsometry K.subtypeₗᵢ
    have hlev : ∑ k, ν k * ∑ b, ‖inner ℂ (ψ k) ((o b : K) : V)‖ ^ 2 =
        hilbertSchmidtNormSq S := by
      have := sum_eigenvalues_mul_eq hS K
      rw [hSP] at this
      exact_mod_cast this
    have hle := gramDeterminant_spectralScaling_le ψ ν (fun b => ((o b : K) : V)) ho hK hlev
      (sum_sq_eigenvalues_eq hS) hsw
    rw [hEc, gramDeterminant_combination]
    conv_rhs => rw [hc', gramDeterminant_combination, gramDeterminant_orthonormal ho]
    have hA : 0 ≤ ‖A.det‖ ^ 2 := by positivity
    calc ‖A.det‖ ^ 2 * gramDeterminant (fun b => spectralScaling ψ cf ((o b : K) : V))
        ≤ ‖A.det‖ ^ 2 * (1 - hilbertSchmidtNormSq S / (4 * (finrank ℂ K : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hle hA
      _ = (1 - hilbertSchmidtNormSq S / (4 * (finrank ℂ K : ℝ) ^ 2)) * (‖A.det‖ ^ 2 * 1) := by
          ring

end B0139
