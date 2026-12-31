module

public import B0196.Wreath.Congr

@[expose] public section

namespace B0196

open Statements

noncomputable section

namespace restrictedWreath

variable {K X : Type*} [Group K] (ρ : K →* Equiv.Perm X)

def productAction (g : restrictedWreath K) (y : Multiplicative ℤ → X) : Multiplicative ℤ → X :=
  fun k => ρ ((g : K ≀ᵣ Multiplicative ℤ).left k) (y ((g : K ≀ᵣ Multiplicative ℤ).right⁻¹ * k))

theorem productAction_one (y : Multiplicative ℤ → X) : productAction ρ 1 y = y := by
  funext k
  simp [productAction]

theorem productAction_mul (g h : restrictedWreath K) (y : Multiplicative ℤ → X) :
    productAction ρ (g * h) y = productAction ρ g (productAction ρ h y) := by
  funext k
  simp [productAction, mul_inv_rev, mul_assoc, Equiv.Perm.coe_mul]

def productPerm : restrictedWreath K →* Equiv.Perm (Multiplicative ℤ → X) where
  toFun g :=
    { toFun := productAction ρ g
      invFun := productAction ρ g⁻¹
      left_inv := fun y => by rw [← productAction_mul, inv_mul_cancel, productAction_one]
      right_inv := fun y => by rw [← productAction_mul, mul_inv_cancel, productAction_one] }
  map_one' := by
    ext y
    simp [productAction_one]
  map_mul' g h := by
    ext y
    simp [productAction_mul]

theorem productPerm_apply (g : restrictedWreath K) (y : Multiplicative ℤ → X)
    (k : Multiplicative ℤ) :
    productPerm ρ g y k =
      ρ ((g : K ≀ᵣ Multiplicative ℤ).left k) (y ((g : K ≀ᵣ Multiplicative ℤ).right⁻¹ * k)) :=
  rfl

theorem productPerm_injective (hρ : Function.Injective ρ) {x₀ x₁ : X} (hx : x₀ ≠ x₁) :
    Function.Injective (productPerm ρ) := by
  classical
  rw [injective_iff_map_eq_one]
  intro g hg
  have hy (y : Multiplicative ℤ → X) (k : Multiplicative ℤ) :
      ρ ((g : K ≀ᵣ Multiplicative ℤ).left k) (y ((g : K ≀ᵣ Multiplicative ℤ).right⁻¹ * k)) =
        y k := by
    rw [← productPerm_apply, hg]
    rfl
  by_cases hq : (g : K ≀ᵣ Multiplicative ℤ).right = 1
  · refine restrictedWreath.ext (funext fun k => ?_) hq
    apply hρ
    change ρ ((g : K ≀ᵣ Multiplicative ℤ).left k) = ρ 1
    rw [map_one]
    ext x
    have := hy (fun _ => x) k
    simpa [hq] using this
  · exfalso
    set q := (g : K ≀ᵣ Multiplicative ℤ).right
    have hq' : q⁻¹ ≠ 1 := inv_ne_one.mpr hq
    let y : Multiplicative ℤ → X := Function.update (fun _ => x₀) q⁻¹
      ((ρ ((g : K ≀ᵣ Multiplicative ℤ).left 1))⁻¹ x₁)
    have h := hy y 1
    rw [mul_one] at h
    have h1 : y q⁻¹ = (ρ ((g : K ≀ᵣ Multiplicative ℤ).left 1))⁻¹ x₁ := by simp [y]
    have h2 : y 1 = x₀ := by simp [y, Ne.symm hq']
    rw [h1, h2] at h
    apply hx
    rw [← h]
    exact Equiv.apply_symm_apply _ _

end restrictedWreath

end

end B0196
