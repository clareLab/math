module

public import Mathlib.Tactic.LinearCombination
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

@[expose] public section

namespace B0169

open Module LinearMap

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]

def HasSlopeGT (B : Submodule K (W →ₗ[K] W →ₗ[K] K)) (L : ℕ) : Prop :=
  ∀ D : Submodule K (W →ₗ[K] W →ₗ[K] K), D ≤ B → D ≠ ⊥ →
    ∃ β ∈ D, L * finrank K D < finrank K (range β)

theorem HasSlopeGT.mono {B : Submodule K (W →ₗ[K] W →ₗ[K] K)} {L L' : ℕ} (hB : HasSlopeGT B L)
    (hL : L' ≤ L) : HasSlopeGT B L' := fun D hD h0 => by
  obtain ⟨β, hβ, h⟩ := hB D hD h0
  exact ⟨β, hβ, lt_of_le_of_lt (Nat.mul_le_mul_right _ hL) h⟩

theorem HasSlopeGT.anti {B B' : Submodule K (W →ₗ[K] W →ₗ[K] K)} {L : ℕ} (hB : HasSlopeGT B L)
    (hB' : B' ≤ B) : HasSlopeGT B' L := fun D hD h0 => hB D (hD.trans hB') h0

theorem sum_smul_mem_range_dualMap_pi {b : ℕ} (ℓ : Fin b → Dual K W) (a : Fin b → K) :
    ∑ i, a i • ℓ i ∈ range (LinearMap.pi ℓ).dualMap := by
  refine ⟨∑ i, a i • LinearMap.proj i, ?_⟩
  ext y
  simp [LinearMap.dualMap_apply]

theorem eq_zero_of_finrank_range_pi_eq_zero {b : ℕ} {ℓ : Fin b → Dual K W}
    (h : finrank K (range (LinearMap.pi ℓ)) = 0) : ℓ = 0 := by
  have h' := LinearMap.range_eq_bot.1 (Submodule.finrank_eq_zero.1 h)
  funext i
  ext w
  simpa using congrFun (LinearMap.congr_fun h' w) i

variable [FiniteDimensional K W]

theorem finrank_range_le_of_apply_eq {b c : ℕ} (P : (W →ₗ[K] W →ₗ[K] K)) (ℓ : Fin b → Dual K W)
    (ℓ' : Fin c → Dual K W) (a : W → Fin b → K) (a' : W → Fin c → K)
    (h : ∀ x y, P x y = ∑ i, a x i * ℓ i y + ∑ j, a' y j * ℓ' j x) :
    finrank K (range P) ≤
      finrank K (range (LinearMap.pi ℓ)) + finrank K (range (LinearMap.pi ℓ')) := by
  set N := ker (LinearMap.pi ℓ')
  set U := range (LinearMap.pi ℓ).dualMap
  have hU : ∀ x ∈ N, P x ∈ U := by
    intro x hx
    have hx' : ∀ j, ℓ' j x = 0 := fun j => by
      simpa using congrFun (mem_ker.1 hx) j
    have e : P x = ∑ i, a x i • ℓ i := by
      ext y
      simp [h, hx']
    rw [e]
    exact sum_smul_mem_range_dualMap_pi ℓ (a x)
  have h1 := (P.domRestrict N).finrank_range_add_finrank_ker
  have h2 := P.finrank_range_add_finrank_ker
  have h3 := (LinearMap.pi ℓ').finrank_range_add_finrank_ker
  have h4 : finrank K (range (P.domRestrict N)) ≤ finrank K U := by
    apply Submodule.finrank_mono
    rintro _ ⟨x, rfl⟩
    exact hU x x.2
  have h5 : finrank K U = finrank K (range (LinearMap.pi ℓ)) :=
    finrank_range_dualMap_eq_finrank_range _
  have h6 : finrank K (ker (P.domRestrict N)) ≤ finrank K (ker P) := by
    rw [← Submodule.finrank_map_subtype_eq N (ker (P.domRestrict N))]
    apply Submodule.finrank_mono
    rintro _ ⟨x, hx, rfl⟩
    simpa using hx
  have hN : finrank K N = finrank K (ker (LinearMap.pi ℓ')) := rfl
  omega

omit [FiniteDimensional K W] in
theorem finrank_range_pi_eq_zero_or_lt {B : Submodule K (W →ₗ[K] W →ₗ[K] K)} {L : ℕ}
    (hB : HasSlopeGT B L) {b : ℕ} (β : Fin b → (W →ₗ[K] W →ₗ[K] K)) (hβB : ∀ i, β i ∈ B)
    (hβ : LinearIndependent K β) (ℓ : Fin b → Dual K W) (ρ : ℕ)
    (hρ : ∀ z, finrank K (range (∑ i, ℓ i z • β i)) ≤ ρ) :
    finrank K (range (LinearMap.pi ℓ)) = 0 ∨ L * finrank K (range (LinearMap.pi ℓ)) < ρ := by
  set Φ := Fintype.linearCombination K β
  have hΦ : Function.Injective Φ := linearIndependent_iff_injective_fintypeLinearCombination.1 hβ
  set D := range (Φ ∘ₗ LinearMap.pi ℓ)
  have hD : finrank K D = finrank K (range (LinearMap.pi ℓ)) := by
    show finrank K (range (Φ ∘ₗ LinearMap.pi ℓ)) = _
    rw [LinearMap.range_comp]
    exact (Submodule.equivMapOfInjective Φ hΦ _).finrank_eq.symm
  by_cases h0 : finrank K (range (LinearMap.pi ℓ)) = 0
  · exact Or.inl h0
  right
  have hDB : D ≤ B := by
    rintro _ ⟨z, rfl⟩
    simp only [LinearMap.comp_apply, Φ, Fintype.linearCombination_apply]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hβB i)
  have hD0 : D ≠ ⊥ := by
    intro hD0
    apply h0
    rw [← hD, hD0, finrank_bot]
  obtain ⟨β', ⟨z, rfl⟩, hlt⟩ := hB D hDB hD0
  rw [hD] at hlt
  refine lt_of_lt_of_le hlt ?_
  have e : (Φ ∘ₗ LinearMap.pi ℓ) z = ∑ i, ℓ i z • β i := by
    simp [Φ, Fintype.linearCombination_apply]
  rw [e]
  exact hρ z

theorem eq_zero_of_sum_eq_zero {B : Submodule K (W →ₗ[K] W →ₗ[K] K)} {L : ℕ} (hB : HasSlopeGT B L)
    (hL : 2 ≤ L) {b : ℕ} (β : Fin b → (W →ₗ[K] W →ₗ[K] K)) (hβB : ∀ i, β i ∈ B)
    (hβ : LinearIndependent K β) (ℓ₁ ℓ₂ ℓ₃ : Fin b → Dual K W)
    (h : ∀ x y z, ∑ i, (β i x y * ℓ₃ i z + β i x z * ℓ₂ i y + β i y z * ℓ₁ i x) = 0) :
    ℓ₁ = 0 ∧ ℓ₂ = 0 ∧ ℓ₃ = 0 := by
  have hB2 := hB.mono hL
  have e₃ : finrank K (range (LinearMap.pi ℓ₃)) = 0 ∨ 2 * finrank K (range (LinearMap.pi ℓ₃)) <
      finrank K (range (LinearMap.pi ℓ₂)) + finrank K (range (LinearMap.pi ℓ₁)) := by
    refine finrank_range_pi_eq_zero_or_lt hB2 β hβB hβ ℓ₃ _ fun z => ?_
    refine finrank_range_le_of_apply_eq _ ℓ₂ ℓ₁ (fun x i => -β i x z) (fun y i => -β i y z) ?_
    intro x y
    have e := h x y z
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at e
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, neg_mul,
      Finset.sum_neg_distrib]
    simp only [mul_comm (ℓ₃ _ z)]
    linear_combination e
  have e₂ : finrank K (range (LinearMap.pi ℓ₂)) = 0 ∨ 2 * finrank K (range (LinearMap.pi ℓ₂)) <
      finrank K (range (LinearMap.pi ℓ₃)) + finrank K (range (LinearMap.pi ℓ₁)) := by
    refine finrank_range_pi_eq_zero_or_lt hB2 β hβB hβ ℓ₂ _ fun y => ?_
    refine finrank_range_le_of_apply_eq _ ℓ₃ ℓ₁ (fun x i => -β i x y) (fun z i => -β i y z) ?_
    intro x z
    have e := h x y z
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at e
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, neg_mul,
      Finset.sum_neg_distrib]
    simp only [mul_comm (ℓ₂ _ y)]
    linear_combination e
  have e₁ : finrank K (range (LinearMap.pi ℓ₁)) = 0 ∨ 2 * finrank K (range (LinearMap.pi ℓ₁)) <
      finrank K (range (LinearMap.pi ℓ₃)) + finrank K (range (LinearMap.pi ℓ₂)) := by
    refine finrank_range_pi_eq_zero_or_lt hB2 β hβB hβ ℓ₁ _ fun x => ?_
    refine finrank_range_le_of_apply_eq _ ℓ₃ ℓ₂ (fun y i => -β i x y) (fun z i => -β i x z) ?_
    intro y z
    have e := h x y z
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at e
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, neg_mul,
      Finset.sum_neg_distrib]
    simp only [mul_comm (ℓ₁ _ x)]
    linear_combination e
  refine ⟨eq_zero_of_finrank_range_pi_eq_zero ?_, eq_zero_of_finrank_range_pi_eq_zero ?_,
    eq_zero_of_finrank_range_pi_eq_zero ?_⟩ <;> omega

end B0169
