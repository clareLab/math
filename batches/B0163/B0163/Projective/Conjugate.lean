module

public import B0163.Projective.CentralExtension

@[expose] public section

namespace B0163

open Statements

variable {G : Type*} [Group G] (α : NormalisedCocycle G)

def conjugateScalar (g n : G) : ℂˣ :=
  ((⟨1, g⟩ : CentralExtension α) * ⟨1, n⟩ * (⟨1, g⟩ : CentralExtension α)⁻¹).scalar

theorem conjugate_element (g n : G) :
    ((⟨1, g⟩ : CentralExtension α) * ⟨1, n⟩ * (⟨1, g⟩ : CentralExtension α)⁻¹).element =
      g * n * g⁻¹ :=
  rfl

theorem conjugate_eq (g n : G) :
    (⟨1, g⟩ : CentralExtension α) * ⟨1, n⟩ * (⟨1, g⟩ : CentralExtension α)⁻¹ =
      ⟨conjugateScalar α g n, g * n * g⁻¹⟩ :=
  rfl

theorem conjugateScalar_mul_cocycle (g n : G) :
    conjugateScalar α g n * α.α (g * n * g⁻¹) g = α.α g n := by
  have h : (⟨1, g⟩ : CentralExtension α) * ⟨1, n⟩ =
      ⟨conjugateScalar α g n, g * n * g⁻¹⟩ * ⟨1, g⟩ := by
    rw [← conjugate_eq, inv_mul_cancel_right]
  have h1 := congrArg CentralExtension.scalar h
  rw [CentralExtension.mul_scalar, CentralExtension.mul_scalar] at h1
  simp only [one_mul, mul_one] at h1
  exact h1.symm

theorem conjugateScalar_mul (g n m : G) :
    conjugateScalar α g n * conjugateScalar α g m * α.α (g * n * g⁻¹) (g * m * g⁻¹) =
      α.α n m * conjugateScalar α g (n * m) := by
  have h1 : (⟨1, n⟩ : CentralExtension α) * ⟨1, m⟩ =
      CentralExtension.central α (α.α n m) * ⟨1, n * m⟩ := by
    refine CentralExtension.ext ?_ ?_
    · show 1 * 1 * α.α n m = α.α n m * 1 * α.α 1 (n * m)
      simp only [α.one_left, mul_one, one_mul]
    · show n * m = 1 * (n * m)
      rw [one_mul]
  have h2 : (⟨1, g⟩ : CentralExtension α) * (⟨1, n⟩ * ⟨1, m⟩) * (⟨1, g⟩ : CentralExtension α)⁻¹ =
      ((⟨1, g⟩ : CentralExtension α) * ⟨1, n⟩ * (⟨1, g⟩ : CentralExtension α)⁻¹) *
        ((⟨1, g⟩ : CentralExtension α) * ⟨1, m⟩ * (⟨1, g⟩ : CentralExtension α)⁻¹) := by
    group
  rw [h1, ← mul_assoc, ← CentralExtension.central_mul_comm, mul_assoc, mul_assoc,
    ← mul_assoc (⟨1, g⟩ : CentralExtension α), conjugate_eq, conjugate_eq, conjugate_eq] at h2
  have h3 := congrArg CentralExtension.scalar h2
  rw [CentralExtension.mul_scalar, CentralExtension.mul_scalar] at h3
  have h4 : (CentralExtension.central α (α.α n m)).scalar = α.α n m := rfl
  have h5 : (CentralExtension.central α (α.α n m)).element = 1 := rfl
  rw [h4, h5, α.one_left, mul_one] at h3
  exact h3.symm

end B0163
