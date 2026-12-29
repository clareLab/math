module

public import B0183.ProP.FiniteRepresentation
public import B0183.Series.TruncatedAction

@[expose] public section

open B0176 B0176.Series

noncomputable section

namespace B0183

open Series

universe u v w z t

variable {D : Type w} [DivisionRing D] {V : Type z} [AddCommGroup V] [Module D V]
  {a b c r : ℕ}

theorem operatorMatrixMap_mul (A : Mat (Module.End D V) a b) (B : Mat (Module.End D V) b c) :
    operatorMatrixMap (A * B) = operatorMatrixMap A ∘ₗ operatorMatrixMap B := by
  apply LinearMap.ext
  intro x
  funext i
  simp only [operatorMatrixMap_apply, LinearMap.comp_apply, Matrix.mul_apply, LinearMap.sum_apply,
    mul_apply_eq_comp, map_sum]
  exact Finset.sum_comm

theorem finrank_operatorMatrixMap_mul_le [FiniteDimensional D V]
    (P : Mat (Module.End D V) r a) (A : Mat (Module.End D V) a c)
    (Q : Mat (Module.End D V) c r) :
    Module.finrank D (LinearMap.range (operatorMatrixMap (P * A * Q))) ≤
      Module.finrank D (LinearMap.range (operatorMatrixMap A)) := by
  rw [operatorMatrixMap_mul, operatorMatrixMap_mul]
  refine (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)).trans ?_
  rw [LinearMap.range_comp]
  exact Submodule.finrank_map_le _ _

theorem finrank_truncated_diagonal_le (D : Type w) [DivisionRing D] (m d r : ℕ) :
    r * (m - d) ≤ Module.finrank Dᵐᵒᵖ (LinearMap.range (operatorMatrixMap
      ((Matrix.diagonal fun _ : Fin r => monomial D d).map (truncatedAction m)))) := by
  let T := operatorMatrixMap
    ((Matrix.diagonal fun _ : Fin r => monomial D d).map (truncatedAction m))
  let L : (Fin r → Fin m → Dᵐᵒᵖ) →ₗ[Dᵐᵒᵖ] (Fin r → Fin (m - d) → Dᵐᵒᵖ) :=
    { toFun := fun x j i => x j ⟨i.val + d, by omega⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hs : Function.Surjective (L ∘ₗ T) := by
    intro y
    choose x hx using fun j => truncatedAction_monomial_surjective D m d (y j)
    refine ⟨x, funext fun j => funext fun i => ?_⟩
    change T x j ⟨i.val + d, by omega⟩ = _
    have ht : T x j = truncatedAction m (monomial D d) (x j) := by
      unfold T
      rw [operatorMatrixMap_apply, Finset.sum_eq_single j]
      · simp
      · intro l _ hl
        simp [Ne.symm hl]
      · simp
    rw [ht]
    exact congrFun (hx j) i
  have he := LinearMap.range_eq_top.mpr hs
  rw [LinearMap.range_comp] at he
  have h := Submodule.finrank_map_le L (LinearMap.range T)
  rw [he, finrank_top, Module.finrank_pi_fintype] at h
  simpa [Module.finrank_pi] using h

theorem finrank_truncatedAction_le {A : Mat (Series D Unit) a c} (m d : ℕ)
    (P : Mat (Series D Unit) r a) (Q : Mat (Series D Unit) c r)
    (h : P * A * Q = Matrix.diagonal fun _ => monomial D d) :
    r * (m - d) ≤ Module.finrank Dᵐᵒᵖ
      (LinearMap.range (operatorMatrixMap (A.map (truncatedAction m)))) := by
  have he := finrank_truncated_diagonal_le D m d r
  rw [← h, Matrix.map_mul, Matrix.map_mul] at he
  exact he.trans (finrank_operatorMatrixMap_mul_le _ _ _)

end B0183
