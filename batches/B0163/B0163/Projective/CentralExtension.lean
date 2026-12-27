module

public import B0163.Statements.Main

@[expose] public section

namespace B0163

open Statements

variable {G : Type*} [Group G]

theorem NormalisedCocycle.inv_left_eq (α : NormalisedCocycle G) (g : G) :
    α.α g⁻¹ g = α.α g g⁻¹ := by
  have h := α.cocycle g g⁻¹ g
  rw [mul_inv_cancel, inv_mul_cancel, α.one_left, α.one_right, mul_one, mul_one] at h
  exact h.symm

@[ext]
structure CentralExtension (α : NormalisedCocycle G) where
  scalar : ℂˣ
  element : G

namespace CentralExtension

variable (α : NormalisedCocycle G)

instance : Group (CentralExtension α) where
  mul x y := ⟨x.scalar * y.scalar * α.α x.element y.element, x.element * y.element⟩
  one := ⟨1, 1⟩
  inv x := ⟨x.scalar⁻¹ * (α.α x.element x.element⁻¹)⁻¹, x.element⁻¹⟩
  mul_assoc x y z := by
    refine CentralExtension.ext ?_ ?_
    · show x.scalar * y.scalar * α.α x.element y.element * z.scalar *
          α.α (x.element * y.element) z.element =
        x.scalar * (y.scalar * z.scalar * α.α y.element z.element) *
          α.α x.element (y.element * z.element)
      have h := α.cocycle x.element y.element z.element
      calc x.scalar * y.scalar * α.α x.element y.element * z.scalar *
            α.α (x.element * y.element) z.element =
          x.scalar * y.scalar * z.scalar *
            (α.α x.element y.element * α.α (x.element * y.element) z.element) := by ac_rfl
        _ = x.scalar * y.scalar * z.scalar *
            (α.α y.element z.element * α.α x.element (y.element * z.element)) := by rw [h]
        _ = _ := by ac_rfl
    · exact mul_assoc _ _ _
  one_mul x := by
    refine CentralExtension.ext ?_ ?_
    · show 1 * x.scalar * α.α 1 x.element = x.scalar
      rw [α.one_left, one_mul, mul_one]
    · exact one_mul _
  mul_one x := by
    refine CentralExtension.ext ?_ ?_
    · show x.scalar * 1 * α.α x.element 1 = x.scalar
      rw [α.one_right, mul_one, mul_one]
    · exact mul_one _
  inv_mul_cancel x := by
    refine CentralExtension.ext ?_ ?_
    · show x.scalar⁻¹ * (α.α x.element x.element⁻¹)⁻¹ * x.scalar *
          α.α x.element⁻¹ x.element = 1
      rw [NormalisedCocycle.inv_left_eq α]
      rw [mul_comm (x.scalar⁻¹ * _) x.scalar, ← mul_assoc, mul_inv_cancel, one_mul,
        inv_mul_cancel]
    · exact inv_mul_cancel _

theorem mul_scalar (x y : CentralExtension α) :
    (x * y).scalar = x.scalar * y.scalar * α.α x.element y.element :=
  rfl

theorem mul_element (x y : CentralExtension α) : (x * y).element = x.element * y.element :=
  rfl

theorem one_scalar : (1 : CentralExtension α).scalar = 1 :=
  rfl

theorem one_element : (1 : CentralExtension α).element = 1 :=
  rfl

def projection : CentralExtension α →* G where
  toFun x := x.element
  map_one' := rfl
  map_mul' _ _ := rfl

def central (z : ℂˣ) : CentralExtension α :=
  ⟨z, 1⟩

theorem central_mul_comm (z : ℂˣ) (x : CentralExtension α) :
    central α z * x = x * central α z := by
  refine CentralExtension.ext ?_ ?_
  · show z * x.scalar * α.α 1 x.element = x.scalar * z * α.α x.element 1
    rw [α.one_left, α.one_right, mul_comm z]
  · show 1 * x.element = x.element * 1
    rw [one_mul, mul_one]

theorem eq_central_mul (x : CentralExtension α) : x = central α x.scalar * ⟨1, x.element⟩ := by
  refine CentralExtension.ext ?_ ?_
  · show x.scalar = x.scalar * 1 * α.α 1 x.element
    rw [α.one_left, mul_one, mul_one]
  · show x.element = 1 * x.element
    rw [one_mul]

end CentralExtension

variable {N : ℕ}

noncomputable def unitsSmulGL (z : ℂˣ) (A : GL (Fin N) ℂ) : GL (Fin N) ℂ :=
  ⟨(z : ℂ) • (A : Matrix (Fin N) (Fin N) ℂ), ((z⁻¹ : ℂˣ) : ℂ) • ((A⁻¹ : GL (Fin N) ℂ) :
      Matrix (Fin N) (Fin N) ℂ),
    by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Units.mul_inv, one_smul, Units.mul_inv],
    by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Units.inv_mul, one_smul, Units.inv_mul]⟩

theorem unitsSmulGL_val (z : ℂˣ) (A : GL (Fin N) ℂ) :
    (unitsSmulGL z A : Matrix (Fin N) (Fin N) ℂ) = (z : ℂ) • (A : Matrix (Fin N) (Fin N) ℂ) :=
  rfl

noncomputable def scalarExtension (α : NormalisedCocycle G) (ρ : G → GL (Fin N) ℂ)
    (hρ : IsProjectiveRepresentation α ρ) : CentralExtension α →* GL (Fin N) ℂ where
  toFun x := unitsSmulGL x.scalar (ρ x.element)
  map_one' := by
    apply Units.ext
    rw [unitsSmulGL_val, CentralExtension.one_scalar, CentralExtension.one_element, Units.val_one,
      one_smul, Units.val_one]
    have h := hρ 1 1
    rw [α.one_left, Units.val_one, one_smul, mul_one] at h
    calc (ρ 1 : Matrix (Fin N) (Fin N) ℂ) = (((ρ 1)⁻¹ : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) *
          ((ρ 1 : Matrix (Fin N) (Fin N) ℂ) * ρ 1) := by
          rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
      _ = 1 := by rw [h, Units.inv_mul]
  map_mul' x y := by
    apply Units.ext
    rw [unitsSmulGL_val, Units.val_mul, unitsSmulGL_val, unitsSmulGL_val,
      CentralExtension.mul_scalar,
      CentralExtension.mul_element, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hρ, smul_smul,
      Units.val_mul, Units.val_mul]

theorem scalarExtension_apply (α : NormalisedCocycle G) (ρ : G → GL (Fin N) ℂ)
    (hρ : IsProjectiveRepresentation α ρ) (x : CentralExtension α) :
    (scalarExtension α ρ hρ x : Matrix (Fin N) (Fin N) ℂ) =
      (x.scalar : ℂ) • (ρ x.element : Matrix (Fin N) (Fin N) ℂ) :=
  rfl

theorem isProjectiveRepresentation_of_hom (α : NormalisedCocycle G)
    (R : CentralExtension α →* GL (Fin N) ℂ)
    (hR : ∀ z : ℂˣ, (R (CentralExtension.central α z) : Matrix (Fin N) (Fin N) ℂ) =
      (z : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) :
    IsProjectiveRepresentation α (fun g => R ⟨1, g⟩) := by
  intro g h
  have e : (⟨1, g⟩ : CentralExtension α) * ⟨1, h⟩ =
      CentralExtension.central α (α.α g h) * ⟨1, g * h⟩ := by
    refine CentralExtension.ext ?_ ?_
    · show 1 * 1 * α.α g h = α.α g h * 1 * α.α 1 (g * h)
      simp only [α.one_left, mul_one, one_mul]
    · show g * h = 1 * (g * h)
      rw [one_mul]
  rw [← Units.val_mul, ← map_mul, e, map_mul, Units.val_mul, hR, Matrix.smul_mul,
    Matrix.one_mul]

end B0163
