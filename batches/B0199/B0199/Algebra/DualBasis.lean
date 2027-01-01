module

public import B0199.Cohomology.SelmerLowerBound

@[expose] public section

noncomputable section

namespace B0199.Cyclic

variable (p : ℕ) [Fact p.Prime]

theorem eq_sum_single {n : ℕ} (x : SpaceP p n) : x = ∑ k, x k • (Pi.single k 1 : SpaceP p n) := by
  funext i
  simp [Finset.sum_apply, Pi.single_apply]

theorem exists_dual_basis {n n' : ℕ} (hnn : n = n') (M : SpaceP p n ≃ₗ[ℚ_[p]] SpaceP p n)
    (β : SpaceP p n →ₗ[ℚ_[p]] SpaceP p n' →ₗ[ℚ_[p]] ℚ_[p])
    (hβ : ∀ y, (∀ x, β x y = 0) → y = 0) :
    ∃ N : SpaceP p n ≃ₗ[ℚ_[p]] SpaceP p n', ∀ x y, β (M x) (N y) = ∑ k, x k * y k := by
  subst hnn
  let Φ : SpaceP p n →ₗ[ℚ_[p]] SpaceP p n := LinearMap.pi fun k => β (M (Pi.single k 1))
  have hΦ : ∀ x y, β (M x) y = ∑ k, x k * Φ y k := by
    intro x y
    conv_lhs => rw [eq_sum_single p x]
    simp [Φ, map_sum, map_smul]
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    refine hβ y fun x => ?_
    rw [← M.apply_symm_apply x, hΦ, hy]
    simp
  let E := LinearEquiv.ofInjectiveEndo Φ hinj
  refine ⟨E.symm, fun x y => ?_⟩
  rw [hΦ]
  have : Φ (E.symm y) = y := E.apply_symm_apply y
  rw [this]

theorem dual_lattice_eq {n n' : ℕ} (M : SpaceP p n ≃ₗ[ℚ_[p]] SpaceP p n)
    (β : SpaceP p n →ₗ[ℚ_[p]] SpaceP p n' →ₗ[ℚ_[p]] ℚ_[p]) (N : SpaceP p n ≃ₗ[ℚ_[p]] SpaceP p n')
    (hN : ∀ x y, β (M x) (N y) = ∑ k, x k * y k) :
    {y | ∀ x ∈ M '' integralCube p n, ‖β x y‖ ≤ 1} = N '' integralCube p n := by
  ext y
  constructor
  · intro hy
    refine ⟨N.symm y, fun k => ?_, N.apply_symm_apply y⟩
    have h := hy (M (Pi.single k 1)) ⟨_, fun i => ?_, rfl⟩
    · rw [← N.apply_symm_apply y, hN] at h
      simpa [Pi.single_apply] using h
    · by_cases hik : i = k
      · subst hik
        simp
      · simp [hik]
  · rintro ⟨y₀, hy₀, rfl⟩ _ ⟨x₀, hx₀, rfl⟩
    rw [hN]
    exact norm_sum_le_one _ _ fun k _ => norm_mul_le_one p (hx₀ k) (hy₀ k)

end B0199.Cyclic
