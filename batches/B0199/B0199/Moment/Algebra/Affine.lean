module

public import B0199.Moment.Algebra.Conditions
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Group.Subgroup.Lattice

public section

namespace B0199.Moment.Algebra

theorem affineLinearization : AffineLinearization := by
  intro G _ R _ M _ _ ρ ρ₁ hρ hρ₁ v y y₀ χ χ₀ hχ hχ₀ h h₀
  have hv : ∀ g k, v (g * k) = v g + ρ g (v k) := fun g k => (h g k).1
  have ha : ∀ (χ' : G → R) (y' : G → M), (∀ g k, χ' (g * k) = χ' g + χ' k) →
      IsLevelTwoCocycle ρ ρ₁ χ' v y' → ∀ g k, y' (g * k) - χ' (g * k) • v (g * k) =
        (y' g - χ' g • v g) + ρ g (y' k - χ' k • v k) + ρ₁ g (v k) - χ' k • v g := by
    intro χ' y' hχ' h' g k
    rw [(h' g k).2, hχ', hv]
    simp only [map_sub, map_smul]
    module
  refine ⟨hv, ha χ y hχ h, fun g k => ?_, fun g k x => ?_⟩
  · simp only [affineAction, Prod.mk_add_mk, Prod.mk.injEq]
    have e1 := ha χ y hχ h g k
    have e2 := ha χ₀ y₀ hχ₀ h₀ g k
    constructor
    · rw [show y (g * k) - χ (g * k) • v (g * k) - (y₀ (g * k) - χ₀ (g * k) • v (g * k)) =
        (y (g * k) - χ (g * k) • v (g * k)) - (y₀ (g * k) - χ₀ (g * k) • v (g * k)) from rfl,
        e1, e2]
      simp only [map_sub, map_smul]
      module
    · rw [hχ, hχ₀]
      ring
  · obtain ⟨t, r⟩ := x
    simp only [affineAction, hρ, LinearMap.comp_apply, hv, map_sub, map_smul, Prod.mk.injEq,
      and_true]
    module

theorem levelTwo_one {G R M : Type} [Group G] [CommRing R] [AddCommGroup M] [Module R M]
    {ρ ρ₁ : G → M →ₗ[R] M} {χ : G → R} {v y : G → M} (h1 : ρ 1 = LinearMap.id)
    (h : IsLevelTwoCocycle ρ ρ₁ χ v y) : v 1 = 0 ∧ y 1 = 0 := by
  have e := h 1 1
  rw [one_mul, h1, LinearMap.id_apply, LinearMap.id_apply] at e
  have hv : v 1 = 0 := left_eq_add.mp e.1
  refine ⟨hv, ?_⟩
  have e2 := e.2
  rw [hv, map_zero, smul_zero, add_zero, add_zero] at e2
  exact left_eq_add.mp e2

theorem localTameCondition : LocalTameCondition := by
  intro G _ R _ M _ _ ρ ρ₁ τ φ hgen hρ h1 hρ₁ hτ hτ₁ v y χ γ hχ hχτ hc hvτ
  have hτx : ∀ x, ρ τ x = x := fun x => by rw [hτ, LinearMap.id_apply]
  have hτ₁x : ∀ x, ρ₁ τ x = 0 := fun x => by rw [hτ₁, LinearMap.zero_apply]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨s, w, hsw⟩
    refine ⟨s, (hsw φ).1, ⟨w, ?_⟩, ?_⟩
    · rw [(hsw φ).2, (hsw φ).1, LinearMap.sub_apply, LinearMap.id_apply]
      module
    · rw [(hsw τ).2, hvτ, hτx, hτx, hτ₁x, hχτ]
      module
  · rintro ⟨s, hvφ, ⟨w, hw⟩, hτs⟩
    refine ⟨s, w, ?_⟩
    let v' : G → M := fun g => ρ g s - s
    let y' : G → M := fun g => ρ g w - w + ρ₁ g s + χ g • ρ g s
    have hc' : IsLevelTwoCocycle ρ ρ₁ χ v' y' := by
      intro g k
      simp only [v', y', hρ, hρ₁, hχ, LinearMap.comp_apply, LinearMap.add_apply, map_add,
        map_sub, map_smul]
      constructor
      · module
      · module
    have one := levelTwo_one h1 hc
    have one' := levelTwo_one h1 hc'
    let H : Subgroup G :=
      { carrier := {g | v g = v' g ∧ y g = y' g}
        mul_mem' := by
          rintro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
          refine ⟨?_, ?_⟩
          · rw [(hc a b).1, (hc' a b).1, ha1, hb1]
          · rw [(hc a b).2, (hc' a b).2, ha2, hb2, hb1]
        one_mem' := ⟨one.1.trans one'.1.symm, one.2.trans one'.2.symm⟩
        inv_mem' := by
          rintro a ⟨ha1, ha2⟩
          have inv : ∀ x, ρ a⁻¹ (ρ a x) = x := fun x => by
            rw [← LinearMap.comp_apply, ← hρ, inv_mul_cancel, h1, LinearMap.id_apply]
          have e1 := (hc a a⁻¹).1
          have e1' := (hc' a a⁻¹).1
          rw [mul_inv_cancel, one.1] at e1
          rw [mul_inv_cancel, one'.1] at e1'
          have hv1 : v a⁻¹ = v' a⁻¹ := by
            have : ρ a (v a⁻¹) = ρ a (v' a⁻¹) := by
              rw [ha1] at e1
              have := e1.symm.trans e1'
              exact add_left_cancel this
            rw [← inv (v a⁻¹), this, inv]
          refine ⟨hv1, ?_⟩
          have e2 := (hc a a⁻¹).2
          have e2' := (hc' a a⁻¹).2
          rw [mul_inv_cancel, one.2] at e2
          rw [mul_inv_cancel, one'.2] at e2'
          have : ρ a (y a⁻¹) = ρ a (y' a⁻¹) := by
            rw [ha2, hv1] at e2
            have := e2.symm.trans e2'
            have := add_right_cancel (add_right_cancel this)
            exact add_left_cancel this
          rw [← inv (y a⁻¹), this, inv] }
    have hτH : τ ∈ H := by
      refine ⟨?_, ?_⟩
      · change v τ = ρ τ s - s
        rw [hvτ, hτx, sub_self]
      · change y τ = ρ τ w - w + ρ₁ τ s + χ τ • ρ τ s
        rw [hτx, hτx, hτ₁x, sub_self, zero_add, zero_add, hχτ, ← hτs, hvτ, smul_zero, sub_zero]
    have hφH : φ ∈ H := by
      refine ⟨hvφ, ?_⟩
      change y φ = ρ φ w - w + ρ₁ φ s + χ φ • ρ φ s
      rw [LinearMap.sub_apply, LinearMap.id_apply] at hw
      have : y φ = (ρ φ w - w) + χ φ • v φ + ρ₁ φ s + χ φ • s := by
        rw [hw]
        abel
      rw [this, hvφ]
      module
    have hle : Subgroup.closure {τ, φ} ≤ H := by
      rw [Subgroup.closure_le]
      intro g hg
      rcases hg with rfl | rfl
      · exact hτH
      · exact hφH
    intro g
    have hg : g ∈ H := hle (hgen ▸ Subgroup.mem_top g)
    exact hg
  · intro x
    by_cases hx : ∃ s, ρ φ s - s = x
    · right
      obtain ⟨s₀, hs₀⟩ := hx
      refine ⟨s₀, fun s => ?_⟩
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, map_sub]
      constructor
      · intro hs
        rw [← hs₀] at hs
        rw [sub_eq_zero]
        linear_combination (norm := module) hs
      · intro hs
        rw [← hs₀]
        linear_combination (norm := module) hs
    · left
      intro s hs
      exact hx ⟨s, hs⟩

end B0199.Moment.Algebra
