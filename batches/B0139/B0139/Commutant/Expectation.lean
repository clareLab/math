module

public import B0139.Commutant.Capacity

@[expose] public section

namespace B0139

open Module Finset LinearMap
open scoped ComplexConjugate

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {h : ℕ}

theorem hilbertSchmidtNormSq_smul (c : ℂ) (T : V →ₗ[ℂ] V) :
    hilbertSchmidtNormSq (c • T) = ‖c‖ ^ 2 * hilbertSchmidtNormSq T := by
  simp only [hilbertSchmidtNormSq, LinearMap.smul_apply, norm_smul, mul_pow, Finset.mul_sum]

theorem hilbertSchmidtNormSq_id :
    hilbertSchmidtNormSq (LinearMap.id : V →ₗ[ℂ] V) = finrank ℂ V := by
  have h1 : ∀ i, ‖(stdOrthonormalBasis ℂ V) i‖ = 1 := (stdOrthonormalBasis ℂ V).orthonormal.1
  simp [hilbertSchmidtNormSq, h1]

theorem hilbertSchmidtInner_id_projectionOnto (K : Submodule ℂ V) :
    hilbertSchmidtInner LinearMap.id (projectionOnto K) = (finrank ℂ K : ℂ) := by
  have e : hilbertSchmidtInner LinearMap.id (projectionOnto K) =
      hilbertSchmidtInner LinearMap.id (projectionOnto K ∘ₗ projectionOnto K) := by
    rw [projectionOnto_comp_self]
  rw [e, hilbertSchmidtInner_id_comp, adjoint_projectionOnto, hilbertSchmidtInner_self,
    hilbertSchmidtNormSq_projectionOnto]
  exact Complex.ofReal_natCast _

theorem norm_sq_projectionOnto_eq_sum (K : Submodule ℂ V) (x : V) :
    ‖projectionOnto K x‖ ^ 2 = ∑ a, ‖inner ℂ ((stdOrthonormalBasis ℂ K a : K) : V) x‖ ^ 2 := by
  have h := sum_norm_sq_inner (stdOrthonormalBasis ℂ K)
    (⟨projectionOnto K x, projectionOnto_apply_mem K _⟩ : K)
  rw [show ‖projectionOnto K x‖ =
    ‖(⟨projectionOnto K x, projectionOnto_apply_mem K _⟩ : K)‖ from rfl, ← h]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Submodule.coe_inner, ← inner_projectionOnto_left_eq_right,
    projectionOnto_eq_self K (stdOrthonormalBasis ℂ K a).2]

theorem inner_projectionOnto_self (K : Submodule ℂ V) (x : V) :
    inner ℂ x (projectionOnto K x) = ((‖projectionOnto K x‖ ^ 2 : ℝ) : ℂ) := by
  rw [← projectionOnto_idem K x, ← inner_projectionOnto_left_eq_right, projectionOnto_idem,
    inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

structure IsCommutantProjection (U : Fin h → V ≃ₗᵢ[ℂ] V) (T Z : V →ₗ[ℂ] V) : Prop where
  commuting : IsCommuting U Z
  orthogonal : ∀ X, IsCommuting U X → hilbertSchmidtInner X (T - Z) = 0

theorem exists_isCommutantProjection (U : Fin h → V ≃ₗᵢ[ℂ] V) (T : V →ₗ[ℂ] V) :
    ∃ Z, IsCommutantProjection U T Z := by
  obtain ⟨Z, hZ, hZo⟩ := exists_commutant_orthogonal U T
  exact ⟨Z, ⟨hZ, hZo⟩⟩

omit [FiniteDimensional ℂ V] in
theorem IsCommuting.sub {U : Fin h → V ≃ₗᵢ[ℂ] V} {S T : V →ₗ[ℂ] V} (hS : IsCommuting U S)
    (hT : IsCommuting U T) : IsCommuting U (S - T) :=
  (commutant U).sub_mem hS hT

omit [FiniteDimensional ℂ V] in
theorem IsCommuting.smul {U : Fin h → V ≃ₗᵢ[ℂ] V} {T : V →ₗ[ℂ] V} (c : ℂ)
    (hT : IsCommuting U T) : IsCommuting U (c • T) :=
  (commutant U).smul_mem c hT

theorem IsCommutantProjection.norm_sq_sub_le {U : Fin h → V ≃ₗᵢ[ℂ] V} {T Z Z' : V →ₗ[ℂ] V}
    (hZ : IsCommutantProjection U T Z) (hZ' : IsCommuting U Z') :
    hilbertSchmidtNormSq (T - Z) ≤ hilbertSchmidtNormSq (T - Z') := by
  have e : T - Z' = (T - Z) + (Z - Z') := by abel
  have h0 : hilbertSchmidtInner (T - Z) (Z - Z') = 0 := by
    rw [← hilbertSchmidtInner_conj, hZ.orthogonal _ (hZ.commuting.sub hZ'), map_zero]
  rw [e, hilbertSchmidtNormSq_add, h0, Complex.zero_re, mul_zero, add_zero]
  linarith [hilbertSchmidtNormSq_nonneg (Z - Z')]

noncomputable def deviation (K : Submodule ℂ V) (Z : V →ₗ[ℂ] V) : V →ₗ[ℂ] V :=
  Z - (((finrank ℂ K : ℝ) / finrank ℂ V : ℝ) : ℂ) • LinearMap.id

theorem IsCommutantProjection.facts {U : Fin h → V ≃ₗᵢ[ℂ] V} {K : Submodule ℂ V}
    {Z : V →ₗ[ℂ] V} (hZ : IsCommutantProjection U (projectionOnto K) Z)
    (hN : 0 < finrank ℂ V) :
    hilbertSchmidtNormSq (projectionOnto K - Z) =
        (finrank ℂ K : ℝ) * (finrank ℂ V - finrank ℂ K) / finrank ℂ V -
          hilbertSchmidtNormSq (deviation K Z) ∧
      hilbertSchmidtNormSq (deviation K Z) ≤ finrank ℂ K ∧
      hilbertSchmidtInner LinearMap.id (deviation K Z) = 0 ∧
      hilbertSchmidtInner (deviation K Z) (projectionOnto K) =
        (hilbertSchmidtNormSq (deviation K Z) : ℂ) ∧
      LinearMap.adjoint (deviation K Z) = deviation K Z ∧
      IsCommuting U (deviation K Z) := by
  have hN' : (0 : ℝ) < finrank ℂ V := by exact_mod_cast hN
  have hNc : (finrank ℂ V : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hSdef : deviation K Z =
      Z - (((finrank ℂ K : ℝ) / finrank ℂ V : ℝ) : ℂ) • LinearMap.id := rfl
  have hZS : Z = deviation K Z +
      (((finrank ℂ K : ℝ) / finrank ℂ V : ℝ) : ℂ) • LinearMap.id := by
    rw [hSdef, sub_add_cancel]
  have hSc : IsCommuting U (deviation K Z) := hZ.commuting.sub ((isCommuting_id U).smul _)
  have t1 := hZ.orthogonal _ (isCommuting_id U)
  rw [hilbertSchmidtInner_sub_right, hilbertSchmidtInner_id_projectionOnto] at t1
  have hidid : hilbertSchmidtInner (LinearMap.id : V →ₗ[ℂ] V) LinearMap.id =
      ((finrank ℂ V : ℝ) : ℂ) := by
    rw [hilbertSchmidtInner_self, hilbertSchmidtNormSq_id]
  have htr : hilbertSchmidtInner LinearMap.id (deviation K Z) = 0 := by
    rw [hSdef, hilbertSchmidtInner_sub_right, hilbertSchmidtInner_smul_right, hidid,
      ← sub_eq_zero.1 t1]
    push_cast
    field_simp
    ring
  have hSid : hilbertSchmidtInner (deviation K Z) LinearMap.id = 0 := by
    rw [← hilbertSchmidtInner_conj, htr, map_zero]
  have t5 := hZ.orthogonal _ hZ.commuting
  rw [hilbertSchmidtInner_sub_right, sub_eq_zero, hilbertSchmidtInner_self] at t5
  have hPZ : hilbertSchmidtInner (projectionOnto K) Z = (hilbertSchmidtNormSq Z : ℂ) := by
    rw [← hilbertSchmidtInner_conj, t5, Complex.conj_ofReal]
  have hsub : hilbertSchmidtNormSq (projectionOnto K - Z) =
      finrank ℂ K - hilbertSchmidtNormSq Z := by
    rw [hilbertSchmidtNormSq_sub, hPZ, Complex.ofReal_re, hilbertSchmidtNormSq_projectionOnto]
    ring
  have hZn : hilbertSchmidtNormSq Z = hilbertSchmidtNormSq (deviation K Z) +
      ((finrank ℂ K : ℝ) / finrank ℂ V) ^ 2 * finrank ℂ V := by
    conv_lhs => rw [hZS]
    rw [hilbertSchmidtNormSq_add, hilbertSchmidtNormSq_smul, hilbertSchmidtNormSq_id,
      hilbertSchmidtInner_smul_right, hSid, mul_zero, Complex.zero_re, mul_zero, add_zero,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hsubS : hilbertSchmidtNormSq (projectionOnto K - Z) =
      (finrank ℂ K : ℝ) * (finrank ℂ V - finrank ℂ K) / finrank ℂ V -
        hilbertSchmidtNormSq (deviation K Z) := by
    rw [hsub, hZn]
    field_simp
    ring
  refine ⟨hsubS, ?_, htr, ?_, ?_, hSc⟩
  · have h0 := hilbertSchmidtNormSq_nonneg (projectionOnto K - Z)
    have hw0 : (0 : ℝ) ≤ finrank ℂ K := Nat.cast_nonneg _
    have hwN : (finrank ℂ K : ℝ) * (finrank ℂ V - finrank ℂ K) / finrank ℂ V ≤ finrank ℂ K := by
      rw [div_le_iff₀ hN']
      nlinarith
    linarith
  · have t6 := hZ.orthogonal _ hSc
    rw [hilbertSchmidtInner_sub_right, sub_eq_zero] at t6
    rw [t6]
    nth_rw 2 [hZS]
    rw [hilbertSchmidtInner_add_right, hilbertSchmidtInner_smul_right, hSid, mul_zero,
      add_zero, hilbertSchmidtInner_self]
  · have hZa : LinearMap.adjoint Z = Z :=
      commutant_orthogonal_adjoint (adjoint_projectionOnto K) hZ.commuting hZ.orthogonal
    rw [hSdef, map_sub, hZa, map_smulₛₗ, Complex.conj_ofReal, LinearMap.adjoint_id]

end B0139
