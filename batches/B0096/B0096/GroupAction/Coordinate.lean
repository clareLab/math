module

public import Mathlib.GroupTheory.GroupAction.Quotient

@[expose] public section

namespace B0096

noncomputable section

variable {Γ X : Type*} [Group Γ] [MulAction Γ X]

def orbitCoordinate (x : X) : Γ :=
  (MulAction.mem_orbit_iff.1 (MulAction.mem_orbit_symm.1 (MulAction.orbitRel_apply.1
    (Quotient.mk_out (s := MulAction.orbitRel Γ X) x)))).choose

theorem orbitCoordinate_smul_out (x : X) :
    orbitCoordinate (Γ := Γ) x • (Quotient.mk (MulAction.orbitRel Γ X) x).out = x :=
  (MulAction.mem_orbit_iff.1 (MulAction.mem_orbit_symm.1 (MulAction.orbitRel_apply.1
    (Quotient.mk_out (s := MulAction.orbitRel Γ X) x)))).choose_spec

theorem mk_smul_eq (g : Γ) (x : X) :
    Quotient.mk (MulAction.orbitRel Γ X) (g • x) = Quotient.mk (MulAction.orbitRel Γ X) x :=
  Quotient.sound (MulAction.orbitRel_apply.2 (MulAction.mem_orbit_iff.2 ⟨g, rfl⟩))

theorem inv_orbitCoordinate_smul (x : X) :
    (orbitCoordinate (Γ := Γ) x)⁻¹ • x = (Quotient.mk (MulAction.orbitRel Γ X) x).out := by
  rw [inv_smul_eq_iff, orbitCoordinate_smul_out]

variable (hfree : ∀ (g : Γ) (x : X), g • x = x → g = 1)
include hfree

theorem orbitCoordinate_eq {x : X} {g : Γ}
    (h : g • (Quotient.mk (MulAction.orbitRel Γ X) x).out = x) : orbitCoordinate x = g := by
  have e : (g⁻¹ * orbitCoordinate x) • (Quotient.mk (MulAction.orbitRel Γ X) x).out =
      (Quotient.mk (MulAction.orbitRel Γ X) x).out := by
    rw [mul_smul, orbitCoordinate_smul_out, inv_smul_eq_iff, h]
  have := hfree _ _ e
  rw [inv_mul_eq_one] at this
  exact this.symm

theorem orbitCoordinate_smul (h : Γ) (x : X) :
    orbitCoordinate (h • x) = h * orbitCoordinate x := by
  apply orbitCoordinate_eq hfree
  rw [mk_smul_eq, mul_smul, orbitCoordinate_smul_out]

theorem orbitCoordinate_out (o : MulAction.orbitRel.Quotient Γ X) :
    orbitCoordinate (Γ := Γ) o.out = 1 := by
  apply orbitCoordinate_eq hfree
  rw [one_smul]
  exact congrArg Quotient.out (Quotient.out_eq o)

end

end B0096
