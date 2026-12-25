module

public import B0120.Heisenberg.RankFormula

@[expose] public section

namespace B0120

open Module Matrix

variable {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Field K] {b : ℕ}

omit [Field F] [DecidableEq F] in
theorem finrank_range_piMap_comp_equiv (T : F → (Fin b → K) →ₗ[K] (Fin b → K))
    (e : (F → Fin b → K) ≃ₗ[K] (F → Fin b → K)) :
    finrank K ↥(LinearMap.range
        (LinearMap.piMap T ∘ₗ (e : (F → Fin b → K) →ₗ[K] (F → Fin b → K)))) =
      ∑ u, finrank K ↥(LinearMap.range (T u)) := by
  have h := finrank_range_equiv_comp e (LinearMap.piMap T) (LinearEquiv.refl K _)
  rw [LinearEquiv.refl_toLinearMap, LinearMap.id_comp] at h
  rw [h, finrank_range_piMap]

omit [Field F] [Fintype F] [DecidableEq F] in
theorem finrank_range_comp_equiv_eq (T : (F → Fin b → K) →ₗ[K] (F → Fin b → K))
    (e : (F → Fin b → K) ≃ₗ[K] (F → Fin b → K)) :
    finrank K ↥(LinearMap.range (T ∘ₗ (e : (F → Fin b → K) →ₗ[K] (F → Fin b → K)))) =
      finrank K ↥(LinearMap.range T) := by
  have h := finrank_range_equiv_comp e T (LinearEquiv.refl K _)
  rwa [LinearEquiv.refl_toLinearMap, LinearMap.id_comp] at h

omit [Field F] [Fintype F] [DecidableEq F] in
theorem finrank_range_equiv_comp_eq (T : (F → Fin b → K) →ₗ[K] (F → Fin b → K))
    (e : (F → Fin b → K) ≃ₗ[K] (F → Fin b → K)) :
    finrank K ↥(LinearMap.range ((e : (F → Fin b → K) →ₗ[K] (F → Fin b → K)) ∘ₗ T)) =
      finrank K ↥(LinearMap.range T) := by
  have h := finrank_range_equiv_comp (LinearEquiv.refl K _) T e
  rwa [LinearEquiv.refl_toLinearMap, LinearMap.comp_id] at h

omit [DecidableEq F] in
theorem sum_rank_le_fiber (ψ : AddChar F K) (c : Fin b → F) (A B : F → Matrix (Fin b) (Fin b) K)
    (l l' v : F) (hl : l ≠ 0) (hl' : l' ≠ 0) :
    ∑ u, (centralCharacter ψ c l - centralCharacter ψ c l' + characterSum ψ A u -
        characterSum ψ A (v + l' / l * u)).rank ≤
      finrank K ↥(LinearMap.range (fiberOperator ψ c A B l)) +
        finrank K ↥(LinearMap.range (fiberOperator ψ c A B l')) := by
  have hμ : l' / l ≠ 0 := div_ne_zero hl' hl
  set E := LinearEquiv.funCongrLeft K (Fin b → K) (affineEquiv v (l' / l) hμ)
  have hE : ∀ (η : F → Fin b → K) u, E η u = η (v + l' / l * u) := fun _ _ => rfl
  have hX : fiberOperator ψ c A B l ∘ₗ (E : (F → Fin b → K) →ₗ[K] (F → Fin b → K)) -
      (E : (F → Fin b → K) →ₗ[K] (F → Fin b → K)) ∘ₗ fiberOperator ψ c A B l' =
      LinearMap.piMap (fun u => (centralCharacter ψ c l - centralCharacter ψ c l' +
        characterSum ψ A u - characterSum ψ A (v + l' / l * u)).mulVecLin) ∘ₗ
          (E : (F → Fin b → K) →ₗ[K] (F → Fin b → K)) := by
    refine LinearMap.ext fun η => funext fun u => ?_
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, Pi.sub_apply,
      LinearMap.coe_piMap, Pi.map_apply, Matrix.mulVecLin_apply]
    rw [fiberOperator_apply]
    simp only [hE]
    rw [fiberOperator_apply]
    have e1 : ∀ y, v + l' / l * (u + l * y) = v + l' / l * u + l' * y := fun y => by
      field_simp
      ring
    simp only [e1, Matrix.sub_mulVec, Matrix.add_mulVec]
    abel
  have h1 := finrank_range_sub_le
    (fiberOperator ψ c A B l ∘ₗ (E : (F → Fin b → K) →ₗ[K] (F → Fin b → K)))
    ((E : (F → Fin b → K) →ₗ[K] (F → Fin b → K)) ∘ₗ fiberOperator ψ c A B l')
  rw [hX, finrank_range_piMap_comp_equiv, finrank_range_comp_equiv_eq,
    finrank_range_equiv_comp_eq] at h1
  exact h1

theorem sum_rank_le_fiber_add (ψ : AddChar F K) (hψ : ψ ≠ 1) (hq : (Fintype.card F : K) ≠ 0)
    (c : Fin b → F) (A B : F → Matrix (Fin b) (Fin b) K) (l s : F) (hl : l ≠ 0) :
    ∑ σ, (centralCharacter ψ c l + characterSum ψ A s + characterSum ψ B σ).rank ≤
      finrank K ↥(LinearMap.range (fiberOperator ψ c A B l)) +
        ∑ u, (characterSum ψ A u - characterSum ψ A s).rank := by
  set Zs := translationOperator (centralCharacter ψ c l + characterSum ψ A s).mulVecLin
    (fun y => (B y).mulVecLin) l
  have hZ : Zs = fiberOperator ψ c A B l -
      LinearMap.piMap (fun u => (characterSum ψ A u - characterSum ψ A s).mulVecLin) := by
    refine LinearMap.ext fun η => funext fun u => ?_
    simp only [Zs, translationOperator_apply, LinearMap.sub_apply, Pi.sub_apply,
      LinearMap.coe_piMap, Pi.map_apply, Matrix.mulVecLin_apply]
    rw [fiberOperator_apply]
    simp only [Matrix.sub_mulVec, Matrix.add_mulVec]
    abel
  have h1 := finrank_range_sub_le (fiberOperator ψ c A B l)
    (LinearMap.piMap (fun u => (characterSum ψ A u - characterSum ψ A s).mulVecLin))
  rw [← hZ, finrank_range_piMap, finrank_range_translationOperator ψ hψ hq] at h1
  refine le_trans (le_of_eq ?_) h1
  rw [← Equiv.sum_comp (Equiv.mulRight₀ l hl)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have e : (centralCharacter ψ c l + characterSum ψ A s).mulVecLin +
      ∑ y, ψ (σ * (l * y)) • (B y).mulVecLin =
      (centralCharacter ψ c l + characterSum ψ A s + characterSum ψ B (σ * l)).mulVecLin := by
    refine LinearMap.ext fun w => ?_
    simp [characterSum, mul_assoc]
  rw [e]
  rfl

end B0120
