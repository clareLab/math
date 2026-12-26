module

public import B0038.Linear.Defect

@[expose] public section

namespace B0038

open Module

universe u

noncomputable section

variable {k : Type u} [Field k] {V : Type*} [AddCommGroup V] [Module k V]

theorem disjoint_sup_of_disjoint [FiniteDimensional k V] {Z₁ Z₂ C : Submodule k V}
    (h12 : Disjoint Z₁ Z₂) (hC : Disjoint (Z₁ ⊔ Z₂) C) : Disjoint Z₁ (Z₂ ⊔ C) := by
  rw [Submodule.disjoint_def] at h12 hC ⊢
  intro x hx1 hx2
  obtain ⟨y, hy, c, hc, rfl⟩ := Submodule.mem_sup.1 hx2
  have hc' : c ∈ Z₁ ⊔ Z₂ := by
    have hm : (y + c) - y ∈ Z₁ ⊔ Z₂ :=
      sub_mem (Submodule.mem_sup_left hx1) (Submodule.mem_sup_right hy)
    simpa using hm
  have hc0 : c = 0 := hC c hc' hc
  subst hc0
  rw [add_zero] at hx1 ⊢
  exact h12 y hx1 hy

theorem isCompl_three [FiniteDimensional k V] {Z₁ Z₂ C : Submodule k V} (h12 : Disjoint Z₁ Z₂)
    (hC : IsCompl (Z₁ ⊔ Z₂) C) :
    IsCompl Z₁ (Z₂ ⊔ C) ∧ IsCompl Z₂ (Z₁ ⊔ C) ∧ IsCompl C (Z₁ ⊔ Z₂) := by
  refine ⟨⟨disjoint_sup_of_disjoint h12 hC.disjoint, ?_⟩,
    ⟨disjoint_sup_of_disjoint h12.symm (by rw [sup_comm]; exact hC.disjoint), ?_⟩, hC.symm⟩
  · rw [codisjoint_iff, ← sup_assoc, hC.sup_eq_top]
  · rw [codisjoint_iff, ← sup_assoc, sup_comm Z₂ Z₁, hC.sup_eq_top]

section BlockDiag

variable {Z₁ Z₂ C : Submodule k V} (h₁ : IsCompl Z₁ (Z₂ ⊔ C)) (h₂ : IsCompl Z₂ (Z₁ ⊔ C))
  (hC : IsCompl C (Z₁ ⊔ Z₂))

def dsum (A₁ : Module.End k Z₁) (A₂ : Module.End k Z₂) : Module.End k V :=
  Z₁.subtype ∘ₗ A₁ ∘ₗ Submodule.projectionOnto _ _ h₁ +
    Z₂.subtype ∘ₗ A₂ ∘ₗ Submodule.projectionOnto _ _ h₂ +
    C.subtype ∘ₗ Submodule.projectionOnto _ _ hC

theorem dsum_apply [FiniteDimensional k V] (A₁ : Module.End k Z₁) (A₂ : Module.End k Z₂) (x : V) :
    dsum h₁ h₂ hC A₁ A₂ x = ((A₁ (Submodule.projectionOnto _ _ h₁ x) : Z₁) : V) +
      ((A₂ (Submodule.projectionOnto _ _ h₂ x) : Z₂) : V) +
      ((Submodule.projectionOnto _ _ hC x : C) : V) := rfl

theorem sum_projectionOnto_three [FiniteDimensional k V] (x : V) :
    ((Submodule.projectionOnto _ _ h₁ x : Z₁) : V) +
      ((Submodule.projectionOnto _ _ h₂ x : Z₂) : V) +
      ((Submodule.projectionOnto _ _ hC x : C) : V) = x := by
  have hm : x - ((Submodule.projectionOnto _ _ h₁ x : Z₁) : V) ∈ Z₂ ⊔ C := by
    rw [← Submodule.projectionOnto_apply_eq_zero_iff h₁, map_sub,
      Submodule.projectionOnto_apply_left, sub_self]
  obtain ⟨y, hy, c, hc, hyc⟩ := Submodule.mem_sup.1 hm
  have ex : x = ((Submodule.projectionOnto _ _ h₁ x : Z₁) : V) + y + c := by
    rw [add_assoc, hyc]
    abel
  have hp : ((Submodule.projectionOnto _ _ h₁ x : Z₁) : V) ∈ Z₁ := Submodule.coe_mem _
  have e2 : ((Submodule.projectionOnto _ _ h₂ x : Z₂) : V) = y := by
    conv_lhs => rw [ex]
    rw [map_add, map_add,
      Submodule.projectionOnto_apply_of_mem_right h₂ (Submodule.mem_sup_left hp),
      Submodule.projectionOnto_apply_of_mem_left h₂ hy,
      Submodule.projectionOnto_apply_of_mem_right h₂ (Submodule.mem_sup_right hc)]
    simp
  have eC : ((Submodule.projectionOnto _ _ hC x : C) : V) = c := by
    conv_lhs => rw [ex]
    rw [map_add, map_add,
      Submodule.projectionOnto_apply_of_mem_right hC (Submodule.mem_sup_left hp),
      Submodule.projectionOnto_apply_of_mem_right hC (Submodule.mem_sup_right hy),
      Submodule.projectionOnto_apply_of_mem_left hC hc]
    simp
  rw [e2, eC]
  exact ex.symm

theorem proj₁_dsum [FiniteDimensional k V] (A₁ : Module.End k Z₁) (A₂ : Module.End k Z₂) (x : V) :
    Submodule.projectionOnto _ _ h₁ (dsum h₁ h₂ hC A₁ A₂ x) =
      A₁ (Submodule.projectionOnto _ _ h₁ x) := by
  rw [dsum_apply, map_add, map_add, Submodule.projectionOnto_apply_left,
    Submodule.projectionOnto_apply_of_mem_right h₁
      (Submodule.mem_sup_left (Submodule.coe_mem _)),
    Submodule.projectionOnto_apply_of_mem_right h₁
      (Submodule.mem_sup_right (Submodule.coe_mem _)), add_zero, add_zero]

theorem proj₂_dsum [FiniteDimensional k V] (A₁ : Module.End k Z₁) (A₂ : Module.End k Z₂) (x : V) :
    Submodule.projectionOnto _ _ h₂ (dsum h₁ h₂ hC A₁ A₂ x) =
      A₂ (Submodule.projectionOnto _ _ h₂ x) := by
  rw [dsum_apply, map_add, map_add, Submodule.projectionOnto_apply_left,
    Submodule.projectionOnto_apply_of_mem_right h₂
      (Submodule.mem_sup_left (Submodule.coe_mem _)),
    Submodule.projectionOnto_apply_of_mem_right h₂
      (Submodule.mem_sup_right (Submodule.coe_mem _)), zero_add, add_zero]

theorem projC_dsum [FiniteDimensional k V] (A₁ : Module.End k Z₁) (A₂ : Module.End k Z₂) (x : V) :
    Submodule.projectionOnto _ _ hC (dsum h₁ h₂ hC A₁ A₂ x) =
      Submodule.projectionOnto _ _ hC x := by
  rw [dsum_apply, map_add, map_add, Submodule.projectionOnto_apply_left,
    Submodule.projectionOnto_apply_of_mem_right hC
      (Submodule.mem_sup_left (Submodule.coe_mem _)),
    Submodule.projectionOnto_apply_of_mem_right hC
      (Submodule.mem_sup_right (Submodule.coe_mem _)), zero_add, zero_add]

theorem dsum_mul [FiniteDimensional k V] (A₁ B₁ : Module.End k Z₁) (A₂ B₂ : Module.End k Z₂) :
    dsum h₁ h₂ hC A₁ A₂ * dsum h₁ h₂ hC B₁ B₂ = dsum h₁ h₂ hC (A₁ * B₁) (A₂ * B₂) := by
  refine LinearMap.ext fun x => ?_
  rw [mul_apply_eq_comp, dsum_apply h₁ h₂ hC A₁ A₂, proj₁_dsum, proj₂_dsum, projC_dsum,
    dsum_apply, mul_apply_eq_comp, mul_apply_eq_comp]

theorem dsum_one [FiniteDimensional k V] : dsum h₁ h₂ hC (1 : Module.End k Z₁)
    (1 : Module.End k Z₂) = 1 := by
  refine LinearMap.ext fun x => ?_
  rw [dsum_apply, one_apply_eq_self, one_apply_eq_self, one_apply_eq_self,
    sum_projectionOnto_three h₁ h₂ hC x]

theorem dsum_mul_comm [FiniteDimensional k V] {A₁ B₁ : Module.End k Z₁} {A₂ B₂ : Module.End k Z₂}
    (c₁ : A₁ * B₁ = B₁ * A₁) (c₂ : A₂ * B₂ = B₂ * A₂) :
    dsum h₁ h₂ hC A₁ A₂ * dsum h₁ h₂ hC B₁ B₂ = dsum h₁ h₂ hC B₁ B₂ * dsum h₁ h₂ hC A₁ A₂ := by
  rw [dsum_mul, dsum_mul, c₁, c₂]

theorem isUnit_dsum [FiniteDimensional k V] {A₁ : Module.End k Z₁} {A₂ : Module.End k Z₂}
    (u₁ : IsUnit A₁)
    (u₂ : IsUnit A₂) : IsUnit (dsum h₁ h₂ hC A₁ A₂) := by
  obtain ⟨v₁, rfl⟩ := u₁
  obtain ⟨v₂, rfl⟩ := u₂
  refine ⟨⟨dsum h₁ h₂ hC v₁ v₂, dsum h₁ h₂ hC ↑v₁⁻¹ ↑v₂⁻¹, ?_, ?_⟩, rfl⟩
  · rw [dsum_mul, Units.mul_inv, Units.mul_inv, dsum_one]
  · rw [dsum_mul, Units.inv_mul, Units.inv_mul, dsum_one]

theorem rk_three_le [FiniteDimensional k V] {W₁ W₂ W₃ : Type*} [AddCommGroup W₁] [Module k W₁]
    [FiniteDimensional k W₁]
    [AddCommGroup W₂] [Module k W₂] [FiniteDimensional k W₂]
    [AddCommGroup W₃] [Module k W₃] [FiniteDimensional k W₃]
    (X₁ : W₁ →ₗ[k] V) (X₂ : W₂ →ₗ[k] V) (X₃ : W₃ →ₗ[k] V) (p₁ : V →ₗ[k] W₁)
    (p₂ : V →ₗ[k] W₂) (p₃ : V →ₗ[k] W₃) :
    rk (X₁ ∘ₗ p₁ + X₂ ∘ₗ p₂ + X₃ ∘ₗ p₃) ≤ rk X₁ + rk X₂ + finrank k W₃ :=
  (rk_add_le _ _).trans (add_le_add ((rk_add_le _ _).trans
    (add_le_add (rk_comp_le_left _ _) (rk_comp_le_left _ _)))
    ((rk_comp_le_left _ _).trans (rk_le_finrank_dom _)))

theorem rk_sub_dsum_le [FiniteDimensional k V] (A : Module.End k V) (A₁ : Module.End k Z₁)
    (A₂ : Module.End k Z₂) :
    rk (A - dsum h₁ h₂ hC A₁ A₂) ≤ defect A Z₁ + rk (compress h₁ A - A₁) +
      defect A Z₂ + rk (compress h₂ A - A₂) + finrank k C := by
  have e : A - dsum h₁ h₂ hC A₁ A₂ =
      ((A ∘ₗ Z₁.subtype - Z₁.subtype ∘ₗ compress h₁ A) +
          Z₁.subtype ∘ₗ (compress h₁ A - A₁)) ∘ₗ Submodule.projectionOnto _ _ h₁ +
      ((A ∘ₗ Z₂.subtype - Z₂.subtype ∘ₗ compress h₂ A) +
          Z₂.subtype ∘ₗ (compress h₂ A - A₂)) ∘ₗ Submodule.projectionOnto _ _ h₂ +
      (A ∘ₗ C.subtype - C.subtype) ∘ₗ Submodule.projectionOnto _ _ hC := by
    refine LinearMap.ext fun x => ?_
    have hx := congrArg A (sum_projectionOnto_three h₁ h₂ hC x)
    rw [map_add, map_add] at hx
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, dsum_apply,
      map_sub, Submodule.subtype_apply]
    rw [← hx]
    abel
  rw [e]
  refine (rk_three_le _ _ _ _ _ _).trans ?_
  have b1 := (rk_add_le (A ∘ₗ Z₁.subtype - Z₁.subtype ∘ₗ compress h₁ A)
    (Z₁.subtype ∘ₗ (compress h₁ A - A₁))).trans
    (add_le_add (rk_sub_compress h₁ A).le (rk_comp_le_right (compress h₁ A - A₁) Z₁.subtype))
  have b2 := (rk_add_le (A ∘ₗ Z₂.subtype - Z₂.subtype ∘ₗ compress h₂ A)
    (Z₂.subtype ∘ₗ (compress h₂ A - A₂))).trans
    (add_le_add (rk_sub_compress h₂ A).le (rk_comp_le_right (compress h₂ A - A₂) Z₂.subtype))
  omega

end BlockDiag

end

end B0038
