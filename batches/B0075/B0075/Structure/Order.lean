module

public import B0075.Structure.Commutative
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

namespace B0075

namespace Nilspace

variable {X : Type*} {N : Nilspace X}

theorem difference_add_difference {m : ℕ} {hk : N.IsStep (m + 1)} {x y w : X}
    (hxy : N.Rel m x y) (hyw : N.Rel m y w) :
    difference hk y w + difference hk x y = difference hk x w := by
  symm
  apply difference_eq
  rw [add_vadd, difference_vadd hxy, difference_vadd hyw]

theorem rel_out_factorMap (m : ℕ) (x : X) : N.Rel m (Quotient.out (N.factorMap m x)) x :=
  factorMap_eq_iff.1 (factorMap_out _)

noncomputable def equivFactorProd (m : ℕ) (hk : N.IsStep (m + 1)) :
    X ≃ N.Factor m × N.StructureGroup m hk where
  toFun x := (N.factorMap m x, difference hk (Quotient.out (N.factorMap m x)) x)
  invFun y := y.2 +ᵥ Quotient.out y.1
  left_inv x := difference_vadd (rel_out_factorMap m x)
  right_inv y := by
    have h : N.factorMap m (y.2 +ᵥ Quotient.out y.1) = y.1 :=
      (factorMap_eq_iff.2 (StructureGroup.rel_vadd y.2 _)).symm.trans (factorMap_out y.1)
    refine Prod.ext h ?_
    change difference hk (Quotient.out (N.factorMap m (y.2 +ᵥ Quotient.out y.1)))
      (y.2 +ᵥ Quotient.out y.1) = y.2
    rw [h]
    exact difference_eq rfl

theorem card_eq_card_factor_mul (m : ℕ) (hk : N.IsStep (m + 1)) :
    Nat.card X = Nat.card (N.Factor m) * Nat.card (N.StructureGroup m hk) := by
  rw [Nat.card_congr (equivFactorProd m hk), Nat.card_prod]

theorem subsingleton_of_isStep_zero (h : N.IsStep 0) : Subsingleton X := by
  refine ⟨fun x y => ?_⟩
  have hc := h (fun v => if v 0 = 1 then y else x) (N.ergodic _) (fun _ => x) (N.ergodic _)
    (fun v hv => ?_)
  · have := congrFun hc 1
    simp at this
    exact this.symm
  · have h0 : v 0 ≠ 1 := fun h0 => hv (funext fun i => by
      rw [show i = 0 from Fin.fin_one_eq_zero i]
      exact h0)
    simp [h0]

end Nilspace

end B0075
