module

public import B0088.Kernel.NegativeType
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.GroupTheory.Perm.Basic

@[expose] public section

namespace B0088

open Finset

variable {G : Type*} [Group G] [Fintype G]

theorem isNegativeType_representation {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : G →* H ≃ₗᵢ[ℂ] H) (v : H) : IsNegativeType fun g => ‖π g v - v‖ ^ 2 := by
  refine isNegativeType_of_sum_norm_sq (κ := Unit) (fun a _ => π a v) (fun a b => ?_) fun g => ?_
  · have e : π (a⁻¹ * b) v - v = π a⁻¹ (π b v - π a v) := by
      rw [map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply, map_sub, map_inv,
        LinearIsometryEquiv.coe_inv, LinearIsometryEquiv.symm_apply_apply]
    simp only [Fintype.univ_unit, sum_singleton]
    rw [e, LinearIsometryEquiv.norm_map]
  · have e : π g⁻¹ v - v = π g⁻¹ (v - π g v) := by
      rw [map_sub, map_inv, LinearIsometryEquiv.coe_inv, LinearIsometryEquiv.symm_apply_apply]
    rw [e, LinearIsometryEquiv.norm_map, norm_sub_rev]

theorem isNegativeType_permutation {n d : ℕ} (v : (Fin n → Fin d) → ℂ) :
    IsNegativeType (G := Equiv.Perm (Fin n)) fun g => ∑ x, ‖v (x ∘ g) - v x‖ ^ 2 := by
  have hc : ∀ g : Equiv.Perm (Fin n), ∀ F : (Fin n → Fin d) → ℝ,
      ∑ x, F (x ∘ g) = ∑ x, F x := fun g F =>
    (Equiv.arrowCongr g.symm (Equiv.refl (Fin d))).sum_comp F
  have hs : ∀ g : Equiv.Perm (Fin n), ∑ x, ‖v (x ∘ ⇑g⁻¹) - v x‖ ^ 2 =
      ∑ x, ‖v (x ∘ g) - v x‖ ^ 2 := by
    intro g
    have h1 : ∀ x : Fin n → Fin d, (x ∘ ⇑g) ∘ ⇑g⁻¹ = x := fun x => by
      ext i
      simp
    calc ∑ x, ‖v (x ∘ ⇑g⁻¹) - v x‖ ^ 2 = ∑ x, ‖v ((x ∘ ⇑g) ∘ ⇑g⁻¹) - v (x ∘ ⇑g)‖ ^ 2 :=
          (hc g fun x => ‖v (x ∘ ⇑g⁻¹) - v x‖ ^ 2).symm
      _ = ∑ x, ‖v (x ∘ g) - v x‖ ^ 2 := sum_congr rfl fun x _ => by rw [h1 x, norm_sub_rev]
  refine isNegativeType_of_sum_norm_sq (fun a x => v (x ∘ a)) (fun a b => ?_) hs
  have h1 : ∀ x : Fin n → Fin d, (x ∘ ⇑a⁻¹) ∘ ⇑b = x ∘ ⇑(a⁻¹ * b) := fun x => by
    ext i
    simp [Equiv.Perm.coe_mul]
  have h2 : ∀ x : Fin n → Fin d, (x ∘ ⇑a⁻¹) ∘ ⇑a = x := fun x => by
    ext i
    simp
  calc ∑ x, ‖v (x ∘ ⇑b) - v (x ∘ ⇑a)‖ ^ 2
      = ∑ x, ‖v ((x ∘ ⇑a⁻¹) ∘ ⇑b) - v ((x ∘ ⇑a⁻¹) ∘ ⇑a)‖ ^ 2 :=
        (hc a⁻¹ fun x => ‖v (x ∘ ⇑b) - v (x ∘ ⇑a)‖ ^ 2).symm
    _ = ∑ x, ‖v (x ∘ ⇑(a⁻¹ * b)) - v x‖ ^ 2 := sum_congr rfl fun x _ => by rw [h1 x, h2 x]

end B0088
