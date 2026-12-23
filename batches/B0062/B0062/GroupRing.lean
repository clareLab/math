module

public import B0062.Group.Ambient
public import Mathlib.Algebra.MonoidAlgebra.MapDomain

@[expose] public section

namespace B0062

open Statements

noncomputable section

section

variable (K : Type*) [CommRing K] {G : Type*} [Group G]

def gUnitHom (G : Type*) [Group G] : G →* (MonoidAlgebra K G)ˣ :=
  (Units.map (MonoidAlgebra.of K G)).comp (toUnits : G ≃* Gˣ).toMonoidHom

def gUnit (g : G) : (MonoidAlgebra K G)ˣ := gUnitHom K G g

theorem gUnit_val (g : G) : (gUnit K g : MonoidAlgebra K G) = MonoidAlgebra.of K G g := rfl

theorem gUnit_inv_val (g : G) :
    (↑(gUnit K g)⁻¹ : MonoidAlgebra K G) = MonoidAlgebra.of K G g⁻¹ := by
  rw [gUnit, ← map_inv]
  rfl

def innerHom {R : Type*} [Ring R] (u : Rˣ) : R →+* R where
  toFun r := u * r * ↑u⁻¹
  map_one' := by simp
  map_mul' a b := by simp [mul_assoc]
  map_zero' := by simp
  map_add' a b := by simp [mul_add, add_mul]

theorem innerHom_apply {R : Type*} [Ring R] (u : Rˣ) (r : R) :
    innerHom u r = u * r * ↑u⁻¹ := rfl

def incl : MonoidAlgebra K U →+* MonoidAlgebra K V := MonoidAlgebra.mapDomainRingHom K ιV

theorem incl_of (u : U) : incl K (MonoidAlgebra.of K U u) = MonoidAlgebra.of K V (ιV u) := by
  simp [incl, MonoidAlgebra.mapDomain_single]

theorem incl_conj_yhat (i : Fin 4) (r : MonoidAlgebra K U) :
    (gUnit K (yhat i) : MonoidAlgebra K V) * incl K r * ↑(gUnit K (yhat i))⁻¹ =
      incl K (MonoidAlgebra.mapDomainRingEquiv K (actU i) r) := by
  have h : (innerHom (gUnit K (yhat i))).comp (incl K) =
      (incl K).comp (MonoidAlgebra.mapDomainRingEquiv K (actU i)).toRingHom := by
    apply MonoidAlgebra.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, innerHom_apply, RingEquiv.toRingHom_eq_coe,
        RingHom.coe_coe, MonoidAlgebra.mapDomainRingEquiv_single, map_one]
      rw [show incl K (MonoidAlgebra.single 1 c) = MonoidAlgebra.single 1 c by
        simp [incl, MonoidAlgebra.mapDomain_single]]
      rw [mul_assoc, MonoidAlgebra.single_one_comm, ← mul_assoc, Units.mul_inv, one_mul]
    · intro u
      simp only [RingHom.comp_apply, innerHom_apply, RingEquiv.toRingHom_eq_coe,
        RingHom.coe_coe, MonoidAlgebra.mapDomainRingEquiv_single]
      rw [← MonoidAlgebra.of_apply, ← MonoidAlgebra.of_apply, incl_of, incl_of, gUnit_val,
        gUnit_inv_val, ← map_mul, ← map_mul, yhat_conj]
  exact congrArg (fun f : MonoidAlgebra K U →+* MonoidAlgebra K V => f r) h

end

end

end B0062
