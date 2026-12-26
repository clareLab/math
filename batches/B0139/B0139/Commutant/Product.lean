module

public import B0139.Commutant.Induction
public import Mathlib.Analysis.InnerProductSpace.ProdL2

@[expose] public section

namespace B0139

open Module Finset LinearMap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {h : ℕ}

noncomputable def prodEquiv : WithLp 2 (V × V) ≃ₗ[ℂ] V × V := WithLp.linearEquiv 2 ℂ (V × V)

noncomputable def firstProjection : WithLp 2 (V × V) →ₗ[ℂ] V :=
  LinearMap.fst ℂ V V ∘ₗ (prodEquiv : WithLp 2 (V × V) ≃ₗ[ℂ] V × V).toLinearMap

noncomputable def secondProjection : WithLp 2 (V × V) →ₗ[ℂ] V :=
  LinearMap.snd ℂ V V ∘ₗ (prodEquiv : WithLp 2 (V × V) ≃ₗ[ℂ] V × V).toLinearMap

noncomputable def firstInclusion : V →ₗ[ℂ] WithLp 2 (V × V) :=
  (prodEquiv : WithLp 2 (V × V) ≃ₗ[ℂ] V × V).symm.toLinearMap ∘ₗ LinearMap.inl ℂ V V

noncomputable def secondInclusion : V →ₗ[ℂ] WithLp 2 (V × V) :=
  (prodEquiv : WithLp 2 (V × V) ≃ₗ[ℂ] V × V).symm.toLinearMap ∘ₗ LinearMap.inr ℂ V V

omit [FiniteDimensional ℂ V] in
theorem inner_prod_eq (x y : WithLp 2 (V × V)) :
    inner ℂ x y = inner ℂ (firstProjection x) (firstProjection y) +
      inner ℂ (secondProjection x) (secondProjection y) :=
  WithLp.prod_inner_apply x y

omit [FiniteDimensional ℂ V] in
@[simp]
theorem firstProjection_firstInclusion (v : V) :
    firstProjection (firstInclusion v : WithLp 2 (V × V)) = v := by
  simp [firstProjection, firstInclusion]

omit [FiniteDimensional ℂ V] in
@[simp]
theorem firstProjection_secondInclusion (v : V) :
    firstProjection (secondInclusion v : WithLp 2 (V × V)) = 0 := by
  simp [firstProjection, secondInclusion]

omit [FiniteDimensional ℂ V] in
@[simp]
theorem secondProjection_firstInclusion (v : V) :
    secondProjection (firstInclusion v : WithLp 2 (V × V)) = 0 := by
  simp [secondProjection, firstInclusion]

omit [FiniteDimensional ℂ V] in
@[simp]
theorem secondProjection_secondInclusion (v : V) :
    secondProjection (secondInclusion v : WithLp 2 (V × V)) = v := by
  simp [secondProjection, secondInclusion]

omit [FiniteDimensional ℂ V] in
theorem eq_of_projections {x y : WithLp 2 (V × V)} (h1 : firstProjection x = firstProjection y)
    (h2 : secondProjection x = secondProjection y) : x = y := by
  apply (prodEquiv : WithLp 2 (V × V) ≃ₗ[ℂ] V × V).injective
  exact Prod.ext h1 h2

omit [FiniteDimensional ℂ V] in
theorem firstInclusion_add_secondInclusion (x : WithLp 2 (V × V)) :
    firstInclusion (firstProjection x) + secondInclusion (secondProjection x) = x :=
  eq_of_projections (by simp) (by simp)

omit [FiniteDimensional ℂ V] in
theorem norm_sq_prod_eq (x : WithLp 2 (V × V)) :
    ‖x‖ ^ 2 = ‖firstProjection x‖ ^ 2 + ‖secondProjection x‖ ^ 2 := by
  have h := inner_prod_eq x x
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  exact_mod_cast h

theorem adjoint_firstInclusion :
    LinearMap.adjoint (firstInclusion : V →ₗ[ℂ] WithLp 2 (V × V)) = firstProjection := by
  symm
  rw [LinearMap.eq_adjoint_iff]
  intro x v
  rw [inner_prod_eq]
  simp

theorem adjoint_secondInclusion :
    LinearMap.adjoint (secondInclusion : V →ₗ[ℂ] WithLp 2 (V × V)) = secondProjection := by
  symm
  rw [LinearMap.eq_adjoint_iff]
  intro x v
  rw [inner_prod_eq]
  simp

theorem adjoint_firstProjection :
    LinearMap.adjoint (firstProjection : WithLp 2 (V × V) →ₗ[ℂ] V) = firstInclusion := by
  rw [← adjoint_firstInclusion, LinearMap.adjoint_adjoint]

theorem adjoint_secondProjection :
    LinearMap.adjoint (secondProjection : WithLp 2 (V × V) →ₗ[ℂ] V) = secondInclusion := by
  rw [← adjoint_secondInclusion, LinearMap.adjoint_adjoint]

omit [FiniteDimensional ℂ V] in
theorem hilbertSchmidtNormSq_into_prod {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (S : E →ₗ[ℂ] WithLp 2 (V × V)) :
    hilbertSchmidtNormSq S =
      hilbertSchmidtNormSq (firstProjection ∘ₗ S) +
        hilbertSchmidtNormSq (secondProjection ∘ₗ S) := by
  simp only [hilbertSchmidtNormSq, LinearMap.comp_apply, norm_sq_prod_eq, Finset.sum_add_distrib]

theorem hilbertSchmidtNormSq_prod (T : WithLp 2 (V × V) →ₗ[ℂ] WithLp 2 (V × V)) :
    hilbertSchmidtNormSq T =
      hilbertSchmidtNormSq (firstProjection ∘ₗ T ∘ₗ firstInclusion) +
        hilbertSchmidtNormSq (firstProjection ∘ₗ T ∘ₗ secondInclusion) +
      (hilbertSchmidtNormSq (secondProjection ∘ₗ T ∘ₗ firstInclusion) +
        hilbertSchmidtNormSq (secondProjection ∘ₗ T ∘ₗ secondInclusion)) := by
  have key : ∀ (P : WithLp 2 (V × V) →ₗ[ℂ] V) (I : V →ₗ[ℂ] WithLp 2 (V × V)),
      LinearMap.adjoint P = I → hilbertSchmidtNormSq (P ∘ₗ T) =
        hilbertSchmidtNormSq (P ∘ₗ T ∘ₗ firstInclusion) +
          hilbertSchmidtNormSq (P ∘ₗ T ∘ₗ secondInclusion) := by
    intro P I hPI
    rw [← hilbertSchmidtNormSq_adjoint (P ∘ₗ T), hilbertSchmidtNormSq_into_prod,
      ← hilbertSchmidtNormSq_adjoint (firstProjection ∘ₗ LinearMap.adjoint (P ∘ₗ T)),
      ← hilbertSchmidtNormSq_adjoint (secondProjection ∘ₗ LinearMap.adjoint (P ∘ₗ T))]
    simp only [LinearMap.adjoint_comp, LinearMap.adjoint_adjoint, adjoint_firstProjection,
      adjoint_secondProjection, LinearMap.comp_assoc]
  rw [hilbertSchmidtNormSq_into_prod, key _ _ adjoint_firstProjection,
    key _ _ adjoint_secondProjection]

noncomputable def diagonalIsometry (A : V ≃ₗᵢ[ℂ] V) :
    WithLp 2 (V × V) ≃ₗᵢ[ℂ] WithLp 2 (V × V) :=
  LinearEquiv.isometryOfInner
    ((prodEquiv : WithLp 2 (V × V) ≃ₗ[ℂ] V × V).trans
      ((A.toLinearEquiv.prodCongr A.toLinearEquiv).trans prodEquiv.symm))
    (fun x y => by
      rw [inner_prod_eq, inner_prod_eq x y]
      simp [firstProjection, secondProjection, LinearIsometryEquiv.inner_map_map])

omit [FiniteDimensional ℂ V] in
theorem firstProjection_diagonalIsometry (A : V ≃ₗᵢ[ℂ] V) (x : WithLp 2 (V × V)) :
    firstProjection (diagonalIsometry A x) = A (firstProjection x) := by
  simp [diagonalIsometry, firstProjection]

omit [FiniteDimensional ℂ V] in
theorem secondProjection_diagonalIsometry (A : V ≃ₗᵢ[ℂ] V) (x : WithLp 2 (V × V)) :
    secondProjection (diagonalIsometry A x) = A (secondProjection x) := by
  simp [diagonalIsometry, secondProjection]

omit [FiniteDimensional ℂ V] in
theorem diagonalIsometry_firstInclusion (A : V ≃ₗᵢ[ℂ] V) (v : V) :
    diagonalIsometry A (firstInclusion v) = firstInclusion (A v) :=
  eq_of_projections (by rw [firstProjection_diagonalIsometry]; simp)
    (by rw [secondProjection_diagonalIsometry]; simp)

omit [FiniteDimensional ℂ V] in
theorem diagonalIsometry_secondInclusion (A : V ≃ₗᵢ[ℂ] V) (v : V) :
    diagonalIsometry A (secondInclusion v) = secondInclusion (A v) :=
  eq_of_projections (by rw [firstProjection_diagonalIsometry]; simp)
    (by rw [secondProjection_diagonalIsometry]; simp)

noncomputable def diagonalFamily (U : Fin h → V ≃ₗᵢ[ℂ] V) :
    Fin h → WithLp 2 (V × V) ≃ₗᵢ[ℂ] WithLp 2 (V × V) :=
  fun j => diagonalIsometry (U j)

omit [FiniteDimensional ℂ V] in
theorem block_commutator (A : V ≃ₗᵢ[ℂ] V) (T : WithLp 2 (V × V) →ₗ[ℂ] WithLp 2 (V × V))
    (P : WithLp 2 (V × V) →ₗ[ℂ] V) (I : V →ₗ[ℂ] WithLp 2 (V × V))
    (hP : ∀ x, P (diagonalIsometry A x) = A (P x))
    (hI : ∀ v, diagonalIsometry A (I v) = I (A v)) :
    P ∘ₗ commutator (diagonalIsometry A) T ∘ₗ I = commutator A (P ∘ₗ T ∘ₗ I) := by
  refine LinearMap.ext fun v => ?_
  simp only [commutator, LinearMap.comp_apply, LinearMap.sub_apply, map_sub,
    LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv, hP, hI]

noncomputable def blockSum (Z₁₁ Z₁₂ Z₂₁ Z₂₂ : V →ₗ[ℂ] V) :
    WithLp 2 (V × V) →ₗ[ℂ] WithLp 2 (V × V) :=
  firstInclusion ∘ₗ (Z₁₁ ∘ₗ firstProjection + Z₁₂ ∘ₗ secondProjection) +
    secondInclusion ∘ₗ (Z₂₁ ∘ₗ firstProjection + Z₂₂ ∘ₗ secondProjection)

theorem HasSpectralGap.diagonal {U : Fin h → V ≃ₗᵢ[ℂ] V} {κ : ℝ}
    (hG : HasSpectralGap U κ) : HasSpectralGap (diagonalFamily U) κ := by
  intro T
  set T₁₁ := firstProjection ∘ₗ T ∘ₗ firstInclusion
  set T₁₂ := firstProjection ∘ₗ T ∘ₗ secondInclusion
  set T₂₁ := secondProjection ∘ₗ T ∘ₗ firstInclusion
  set T₂₂ := secondProjection ∘ₗ T ∘ₗ secondInclusion
  obtain ⟨Z₁₁, c₁₁, h₁₁⟩ := hG T₁₁
  obtain ⟨Z₁₂, c₁₂, h₁₂⟩ := hG T₁₂
  obtain ⟨Z₂₁, c₂₁, h₂₁⟩ := hG T₂₁
  obtain ⟨Z₂₂, c₂₂, h₂₂⟩ := hG T₂₂
  refine ⟨blockSum Z₁₁ Z₁₂ Z₂₁ Z₂₂, fun j x => ?_, ?_⟩
  · apply eq_of_projections
    · simp only [diagonalFamily, firstProjection_diagonalIsometry, blockSum,
        LinearMap.add_apply, LinearMap.comp_apply, map_add, firstProjection_firstInclusion,
        firstProjection_secondInclusion, add_zero, secondProjection_diagonalIsometry]
      rw [c₁₁ j, c₁₂ j]
      simp
    · simp only [diagonalFamily, secondProjection_diagonalIsometry, blockSum,
        LinearMap.add_apply, LinearMap.comp_apply, map_add, secondProjection_firstInclusion,
        secondProjection_secondInclusion, zero_add, firstProjection_diagonalIsometry]
      rw [c₂₁ j, c₂₂ j]
      simp
  · have hblock : ∀ (P : WithLp 2 (V × V) →ₗ[ℂ] V) (I : V →ₗ[ℂ] WithLp 2 (V × V)),
        (∀ j, ∀ x, P (diagonalIsometry (U j) x) = U j (P x)) →
        (∀ j, ∀ v, diagonalIsometry (U j) (I v) = I (U j v)) →
        ∀ j, hilbertSchmidtNormSq (P ∘ₗ commutator (diagonalFamily U j) T ∘ₗ I) =
          hilbertSchmidtNormSq (commutator (U j) (P ∘ₗ T ∘ₗ I)) := by
      intro P I hP hI j
      rw [diagonalFamily, block_commutator (U j) T P I (hP j) (hI j)]
    have hc : ∀ j, hilbertSchmidtNormSq (commutator (diagonalFamily U j) T) =
        hilbertSchmidtNormSq (commutator (U j) T₁₁) + hilbertSchmidtNormSq (commutator (U j) T₁₂) +
        (hilbertSchmidtNormSq (commutator (U j) T₂₁) +
          hilbertSchmidtNormSq (commutator (U j) T₂₂)) := by
      intro j
      rw [hilbertSchmidtNormSq_prod,
        hblock _ _ (fun j => firstProjection_diagonalIsometry (U j))
          (fun j => diagonalIsometry_firstInclusion (U j)),
        hblock _ _ (fun j => firstProjection_diagonalIsometry (U j))
          (fun j => diagonalIsometry_secondInclusion (U j)),
        hblock _ _ (fun j => secondProjection_diagonalIsometry (U j))
          (fun j => diagonalIsometry_firstInclusion (U j)),
        hblock _ _ (fun j => secondProjection_diagonalIsometry (U j))
          (fun j => diagonalIsometry_secondInclusion (U j))]
    have hd : hilbertSchmidtNormSq (T - blockSum Z₁₁ Z₁₂ Z₂₁ Z₂₂) =
        hilbertSchmidtNormSq (T₁₁ - Z₁₁) + hilbertSchmidtNormSq (T₁₂ - Z₁₂) +
        (hilbertSchmidtNormSq (T₂₁ - Z₂₁) + hilbertSchmidtNormSq (T₂₂ - Z₂₂)) := by
      rw [hilbertSchmidtNormSq_prod]
      congr 3 <;> refine LinearMap.ext fun v => ?_ <;>
        simp [T₁₁, T₁₂, T₂₁, T₂₂, blockSum]
    rw [hd]
    simp only [hc, Finset.sum_add_distrib]
    have e : ∀ a b c d : ℝ, (1 / (h : ℝ)) * (a + b + (c + d)) =
        (1 / h) * a + (1 / h) * b + ((1 / h) * c + (1 / h) * d) := fun a b c d => by ring
    rw [e]
    have := add_le_add (add_le_add h₁₁ h₁₂) (add_le_add h₂₁ h₂₂)
    linarith

end B0139
