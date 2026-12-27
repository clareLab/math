module

public import B0163.Statements.Main
public import B0163.Subspace.AlmostInvariant

@[expose] public section

namespace B0163

open Module

universe u v w

variable {k U G : Type*} [Field k] [AddCommGroup U] [Module k U] [Group G]

theorem map_eq_of_proportional {f e : U →ₗ[k] U} {c : k} (hc : c ≠ 0) (h : ∀ x, f x = c • e x)
    (Y : Submodule k U) : Y.map f = Y.map e := by
  ext x
  simp only [Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨c • y, Y.smul_mem c hy, by rw [h, map_smul]⟩
  · rintro ⟨y, hy, rfl⟩
    refine ⟨c⁻¹ • y, Y.smul_mem _ hy, ?_⟩
    rw [h, map_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]

theorem isSubspaceAction_of_proportional [FiniteDimensional k U] (τ : G → U ≃ₗ[k] U)
    (hτ : ∀ g h, ∃ c : k, c ≠ 0 ∧ ∀ x, τ (g * h) x = c • τ g (τ h x)) :
    IsSubspaceAction (fun g (Y : Submodule k U) => Y.map (τ g : U →ₗ[k] U)) where
  mul g h Y := by
    obtain ⟨c, hc, hgh⟩ := hτ g h
    rw [← Submodule.map_comp]
    exact (map_eq_of_proportional (f := (τ (g * h) : U →ₗ[k] U))
      (e := (τ g : U →ₗ[k] U) ∘ₗ (τ h : U →ₗ[k] U)) hc (fun x => by simpa using hgh x) Y).symm
  one Y := by
    obtain ⟨c, hc, h1⟩ := hτ 1 1
    have e : ∀ x, (τ 1 : U →ₗ[k] U) x = c⁻¹ • (LinearMap.id : U →ₗ[k] U) x := fun x => by
      have h2 := h1 ((τ 1).symm x)
      simp only [mul_one, LinearEquiv.apply_symm_apply] at h2
      have h3 := congrArg (fun y => c⁻¹ • y) h2
      simp only [smul_smul, inv_mul_cancel₀ hc, one_smul] at h3
      simp only [LinearEquiv.coe_coe, LinearMap.id_apply]
      exact h3.symm
    rw [map_eq_of_proportional (inv_ne_zero hc) e, Submodule.map_id]
  inf g Y Z := Submodule.map_inf _ (τ g).injective
  sup g Y Z := Submodule.map_sup _ _ _
  finrank_eq g Y := LinearEquiv.finrank_map_eq (τ g) Y

theorem almost_invariant_subspace :
    ∀ (k : Type u) [Field k] (U : Type v) [AddCommGroup U] [Module k U] [FiniteDimensional k U]
      (G : Type w) [Group G] (τ : G → U ≃ₗ[k] U),
      (∀ g h, ∃ c : k, c ≠ 0 ∧ ∀ x, τ (g * h) x = c • τ g (τ h x)) →
      ∀ (W : Submodule k U) (r : ℕ),
        (∀ g, finrank k W - finrank k ↥(W ⊓ W.map (τ g : U →ₗ[k] U)) ≤ r) →
        ∃ L : Submodule k U, (∀ g, L.map (τ g : U →ₗ[k] U) = L) ∧
          finrank k W + finrank k L - 2 * finrank k ↥(W ⊓ L) ≤ 2 * r := by
  intro k _ U _ _ _ G _ τ hτ W r hW
  obtain ⟨L, hL, hd⟩ := (isSubspaceAction_of_proportional τ hτ).exists_invariant W r fun g => by
    show finrank k W ≤ finrank k ↥(W ⊓ W.map (τ g : U →ₗ[k] U)) + r
    have := hW g
    omega
  exact ⟨L, hL, by omega⟩

end B0163
