module

public import B0139.Commutant.HilbertSchmidt

@[expose] public section

namespace B0139

open Module Finset LinearMap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

noncomputable def subspaceDistance (W Y : Submodule ℂ V) : ℝ :=
  (finrank ℂ W : ℝ) + finrank ℂ Y - 2 * finrank ℂ ↥(W ⊓ Y)

omit [FiniteDimensional ℂ V] in
theorem subspaceDistance_comm (W Y : Submodule ℂ V) :
    subspaceDistance W Y = subspaceDistance Y W := by
  rw [subspaceDistance, subspaceDistance, inf_comm]
  ring

theorem subspaceDistance_nonneg (W Y : Submodule ℂ V) : 0 ≤ subspaceDistance W Y := by
  have h1 : finrank ℂ ↥(W ⊓ Y) ≤ finrank ℂ W := Submodule.finrank_mono inf_le_left
  have h2 : finrank ℂ ↥(W ⊓ Y) ≤ finrank ℂ Y := Submodule.finrank_mono inf_le_right
  have h1' : (finrank ℂ ↥(W ⊓ Y) : ℝ) ≤ finrank ℂ W := by exact_mod_cast h1
  have h2' : (finrank ℂ ↥(W ⊓ Y) : ℝ) ≤ finrank ℂ Y := by exact_mod_cast h2
  rw [subspaceDistance]
  linarith

theorem subspaceDistance_triangle (A B C : Submodule ℂ V) :
    subspaceDistance A C ≤ subspaceDistance A B + subspaceDistance B C := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (A ⊓ B) (B ⊓ C)
  have h2 : finrank ℂ ↥(A ⊓ B ⊔ B ⊓ C) ≤ finrank ℂ B :=
    Submodule.finrank_mono (sup_le inf_le_right inf_le_left)
  have h3 : finrank ℂ ↥(A ⊓ B ⊓ (B ⊓ C)) ≤ finrank ℂ ↥(A ⊓ C) :=
    Submodule.finrank_mono
      (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_right))
  have h4 : finrank ℂ ↥(A ⊓ B) + finrank ℂ ↥(B ⊓ C) ≤ finrank ℂ B + finrank ℂ ↥(A ⊓ C) := by
    omega
  have h4' : (finrank ℂ ↥(A ⊓ B) : ℝ) + finrank ℂ ↥(B ⊓ C) ≤
      finrank ℂ B + finrank ℂ ↥(A ⊓ C) := by exact_mod_cast h4
  simp only [subspaceDistance]
  linarith

omit [FiniteDimensional ℂ V] in
theorem subspaceDistance_map (g : V ≃ₗ[ℂ] V) (A B : Submodule ℂ V) :
    subspaceDistance (A.map (g : V →ₗ[ℂ] V)) (B.map (g : V →ₗ[ℂ] V)) =
      subspaceDistance A B := by
  rw [subspaceDistance, subspaceDistance, ← Submodule.map_inf _ g.injective,
    LinearEquiv.finrank_map_eq, LinearEquiv.finrank_map_eq, LinearEquiv.finrank_map_eq]

noncomputable def projectionOnto (K : Submodule ℂ V) : V →ₗ[ℂ] V :=
  (K.starProjection : V →L[ℂ] V)

theorem projectionOnto_apply (K : Submodule ℂ V) (v : V) :
    projectionOnto K v = K.starProjection v := rfl

theorem projectionOnto_apply_mem (K : Submodule ℂ V) (v : V) : projectionOnto K v ∈ K :=
  K.starProjection_apply_mem v

theorem projectionOnto_eq_self (K : Submodule ℂ V) {v : V} (hv : v ∈ K) :
    projectionOnto K v = v :=
  K.starProjection_eq_self_iff.mpr hv

theorem projectionOnto_idem (K : Submodule ℂ V) (v : V) :
    projectionOnto K (projectionOnto K v) = projectionOnto K v :=
  projectionOnto_eq_self K (projectionOnto_apply_mem K v)

theorem projectionOnto_comp_self (K : Submodule ℂ V) :
    projectionOnto K ∘ₗ projectionOnto K = projectionOnto K :=
  LinearMap.ext fun v => projectionOnto_idem K v

theorem inner_projectionOnto_left_eq_right (K : Submodule ℂ V) (u v : V) :
    inner ℂ (projectionOnto K u) v = inner ℂ u (projectionOnto K v) :=
  K.inner_starProjection_left_eq_right u v

theorem adjoint_projectionOnto (K : Submodule ℂ V) :
    adjoint (projectionOnto K) = projectionOnto K :=
  ((LinearMap.eq_adjoint_iff (projectionOnto K) (projectionOnto K)).mpr
    (inner_projectionOnto_left_eq_right K)).symm

theorem inner_sub_projectionOnto_eq_zero (K : Submodule ℂ V) (v : V) {w : V} (hw : w ∈ K) :
    inner ℂ (v - projectionOnto K v) w = 0 :=
  K.starProjection_inner_eq_zero v w hw

theorem norm_sq_eq_projectionOnto (K : Submodule ℂ V) (v : V) :
    ‖v‖ ^ 2 = ‖projectionOnto K v‖ ^ 2 + ‖v - projectionOnto K v‖ ^ 2 := by
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) (projectionOnto K v)
    (v - projectionOnto K v) (by
      rw [inner_eq_zero_symm]
      exact inner_sub_projectionOnto_eq_zero K v (projectionOnto_apply_mem K v))
  rw [add_sub_cancel] at h
  rw [sq, sq, sq, h]

theorem norm_projectionOnto_le (K : Submodule ℂ V) (v : V) : ‖projectionOnto K v‖ ≤ ‖v‖ := by
  have h := norm_sq_eq_projectionOnto K v
  have h0 : 0 ≤ ‖v - projectionOnto K v‖ ^ 2 := by positivity
  nlinarith [norm_nonneg (projectionOnto K v), norm_nonneg v]

theorem hilbertSchmidtNormSq_projectionOnto (K : Submodule ℂ V) :
    hilbertSchmidtNormSq (projectionOnto K) = finrank ℂ K := by
  have h1 : ∀ i, ‖projectionOnto K (stdOrthonormalBasis ℂ V i)‖ ^ 2 =
      ∑ k, ‖inner ℂ ((stdOrthonormalBasis ℂ K k : K) : V) (stdOrthonormalBasis ℂ V i)‖ ^ 2 := by
    intro i
    have h := sum_norm_sq_inner (stdOrthonormalBasis ℂ K)
      (⟨projectionOnto K (stdOrthonormalBasis ℂ V i), projectionOnto_apply_mem K _⟩ : K)
    rw [show ‖projectionOnto K (stdOrthonormalBasis ℂ V i)‖ =
      ‖(⟨projectionOnto K (stdOrthonormalBasis ℂ V i), projectionOnto_apply_mem K _⟩ : K)‖
      from rfl, ← h]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Submodule.coe_inner, ← inner_projectionOnto_left_eq_right,
      projectionOnto_eq_self K (stdOrthonormalBasis ℂ K k).2]
  have h2 : ∀ k, ∑ i,
      ‖inner ℂ ((stdOrthonormalBasis ℂ K k : K) : V) (stdOrthonormalBasis ℂ V i)‖ ^ 2 = 1 := by
    intro k
    have h := sum_norm_sq_inner (stdOrthonormalBasis ℂ V) ((stdOrthonormalBasis ℂ K k : K) : V)
    have hn : ‖((stdOrthonormalBasis ℂ K k : K) : V)‖ = 1 :=
      (stdOrthonormalBasis ℂ K).orthonormal.1 k
    rw [hn, one_pow] at h
    rw [← h]
    exact Finset.sum_congr rfl fun i _ => by rw [norm_inner_symm]
  rw [hilbertSchmidtNormSq]
  simp_rw [h1]
  rw [Finset.sum_comm]
  simp_rw [h2]
  simp

theorem hilbertSchmidtNormSq_comp_projectionOnto_le (K : Submodule ℂ V) (T : V →ₗ[ℂ] V) :
    hilbertSchmidtNormSq (T ∘ₗ projectionOnto K) ≤ hilbertSchmidtNormSq T :=
  hilbertSchmidtNormSq_comp_le_right _ (fun v => by
    rw [adjoint_projectionOnto]
    exact norm_projectionOnto_le K v) T

theorem hilbertSchmidtInner_projectionOnto (A B : Submodule ℂ V) :
    hilbertSchmidtInner (projectionOnto A) (projectionOnto B) =
      (hilbertSchmidtNormSq (projectionOnto A ∘ₗ projectionOnto B) : ℂ) := by
  have e1 : hilbertSchmidtInner (projectionOnto A) (projectionOnto B) =
      hilbertSchmidtInner LinearMap.id (projectionOnto A ∘ₗ projectionOnto B) := by
    rw [hilbertSchmidtInner_id_comp, adjoint_projectionOnto]
  have e2 : hilbertSchmidtInner LinearMap.id (projectionOnto A ∘ₗ projectionOnto B) =
      hilbertSchmidtInner LinearMap.id
        (projectionOnto B ∘ₗ (projectionOnto A ∘ₗ projectionOnto B)) := by
    rw [hilbertSchmidtInner_id_comp_comm (projectionOnto B), LinearMap.comp_assoc,
      projectionOnto_comp_self]
  have e3 : hilbertSchmidtInner LinearMap.id
        (projectionOnto B ∘ₗ (projectionOnto A ∘ₗ projectionOnto B)) =
      hilbertSchmidtInner (projectionOnto A ∘ₗ projectionOnto B)
        (projectionOnto A ∘ₗ projectionOnto B) := by
    rw [hilbertSchmidtInner_id_comp, adjoint_projectionOnto, hilbertSchmidtInner_comp_left,
      adjoint_projectionOnto, ← LinearMap.comp_assoc, projectionOnto_comp_self]
  rw [e1, e2, e3, hilbertSchmidtInner_self]

theorem hilbertSchmidtNormSq_projectionOnto_sub_le (A B : Submodule ℂ V) :
    hilbertSchmidtNormSq (projectionOnto A - projectionOnto B) ≤ subspaceDistance A B := by
  have hK : projectionOnto A ∘ₗ projectionOnto B ∘ₗ projectionOnto (A ⊓ B) =
      projectionOnto (A ⊓ B) := by
    refine LinearMap.ext fun v => ?_
    have hm := projectionOnto_apply_mem (A ⊓ B) v
    simp only [LinearMap.comp_apply]
    rw [projectionOnto_eq_self B (Submodule.mem_inf.1 hm).2,
      projectionOnto_eq_self A (Submodule.mem_inf.1 hm).1]
  have hle : (finrank ℂ ↥(A ⊓ B) : ℝ) ≤
      hilbertSchmidtNormSq (projectionOnto A ∘ₗ projectionOnto B) := by
    rw [← hilbertSchmidtNormSq_projectionOnto, ← hK, ← LinearMap.comp_assoc]
    exact hilbertSchmidtNormSq_comp_projectionOnto_le _ _
  have hre : (hilbertSchmidtInner (projectionOnto A) (projectionOnto B)).re =
      hilbertSchmidtNormSq (projectionOnto A ∘ₗ projectionOnto B) := by
    rw [hilbertSchmidtInner_projectionOnto, Complex.ofReal_re]
  rw [hilbertSchmidtNormSq_sub, hre, hilbertSchmidtNormSq_projectionOnto,
    hilbertSchmidtNormSq_projectionOnto, subspaceDistance]
  linarith

end B0139
