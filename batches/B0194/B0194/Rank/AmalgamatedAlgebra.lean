module

public import B0194.Lemmas
public import Mathlib.GroupTheory.PushoutI
public import Mathlib.Algebra.MonoidAlgebra.Lift

@[expose] public noncomputable section

namespace B0194

open MonoidAlgebra

variable {H G : Type*} [Group H] [Group G] (i : H →* G)

abbrev GroupDouble := Monoid.PushoutI (fun _ : Bool => i)

def doubleMap (b : Bool) : G →* GroupDouble i :=
  Monoid.PushoutI.of (φ := fun _ : Bool => i) b

theorem doubleMap_agree : (doubleMap i false).comp i = (doubleMap i true).comp i :=
  (Monoid.PushoutI.of_comp_eq_base (φ := fun _ : Bool => i) false).trans
    (Monoid.PushoutI.of_comp_eq_base (φ := fun _ : Bool => i) true).symm

theorem doubleMap_injective (hi : Function.Injective i) (b : Bool) :
    Function.Injective (doubleMap i b) :=
  Monoid.PushoutI.of_injective (φ := fun _ : Bool => i) (fun _ => hi) b

variable {k U : Type*} [Ring k] [Ring U]

theorem exists_double_lift (a : Bool → MonoidAlgebra k G →+* U)
    (ha : ∀ b, (a b).comp (mapDomainRingHom k i) = (a false).comp (mapDomainRingHom k i)) :
    ∃ r : MonoidAlgebra k (GroupDouble i) →+* U,
      ∀ b x, r (mapDomain (doubleMap i b) x) = a b x := by
  let c := (a false).comp (singleOneRingHom (R := k) (M := G))
  let v (b : Bool) := (a b).toMonoidHom.comp (MonoidAlgebra.of k G)
  have he (b : Bool) (x : H) (t : k) : a b (single (i x) t) = a false (single (i x) t) := by
    have hh := DFunLike.congr_fun (ha b) (single x t)
    change a b (mapDomain i (single x t)) = a false (mapDomain i (single x t)) at hh
    rwa [mapDomain_single] at hh
  have hc (b : Bool) (t : k) : c t = a b (single 1 t) := by
    change a false (single 1 t) = _
    simpa using (he b 1 t).symm
  have hv (b : Bool) : (v b).comp i = (v false).comp i :=
    MonoidHom.ext fun x => he b x 1
  let w : GroupDouble i →* U :=
    Monoid.PushoutI.lift (φ := fun _ : Bool => i) v ((v false).comp i) hv
  have hw (b : Bool) (x : G) : w (doubleMap i b x) = a b (single x 1) :=
    Monoid.PushoutI.lift_of _ _ _ _
  have comm (t : k) (y : GroupDouble i) : Commute (c t) (w y) := by
    have h (b : Bool) (x : G) : Commute (c t) (w (doubleMap i b x)) := by
      rw [hc b, hw]
      change _ * _ = _ * _
      rw [← map_mul, ← map_mul, single_mul_single, single_mul_single, one_mul, one_mul,
        mul_one, mul_one]
    induction y using Monoid.PushoutI.induction_on with
    | of b x => exact h b x
    | base x =>
      rw [← Monoid.PushoutI.of_apply_eq_base _ false]
      exact h false _
    | mul x y hx hy =>
      rw [map_mul]
      exact hx.mul_right hy
  refine ⟨liftNCRingHom c w comm, fun b x => ?_⟩
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [mapDomain_add, map_add, map_add, hx, hy]
  | single x t =>
    rw [mapDomain_single, liftNCRingHom_single, hc b, hw, ← map_mul,
      single_mul_single, one_mul, mul_one]

end B0194
