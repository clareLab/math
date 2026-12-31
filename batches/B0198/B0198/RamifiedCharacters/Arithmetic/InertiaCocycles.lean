module

public import B0198.RamifiedCharacters.Arithmetic.InertiaGenerator
import Mathlib.GroupTheory.SemidirectProduct

public section

namespace B0198.RamifiedCharacters

open Multiplicative

def multiplicativeAction (Q M : Type) [Group Q] [AddCommGroup M] [DistribMulAction Q M] :
    Q →* MulAut (Multiplicative M) where
  toFun g :=
    { toFun := fun x => ofAdd (g • x.toAdd)
      invFun := fun x => ofAdd (g⁻¹ • x.toAdd)
      left_inv := fun x => congrArg ofAdd (inv_smul_smul g x.toAdd)
      right_inv := fun x => congrArg ofAdd (smul_inv_smul g x.toAdd)
      map_mul' := fun x y => congrArg ofAdd (smul_add g x.toAdd y.toAdd) }
  map_one' := MulEquiv.ext fun x => congrArg ofAdd (one_smul Q x.toAdd)
  map_mul' g h := MulEquiv.ext fun x => congrArg ofAdd (mul_smul g h x.toAdd)

theorem inertia_cocycles : Statements.InertiaCocycles := by
  intro F L _ _ _ _ _ p P odd prime lies I τ moved Q M _ _ _ _ _ _ _ _ _ π cp hp hm
    c d cc cd mc md eq
  let A := Multiplicative M ⋊[multiplicativeAction Q M] Q
  let e : A ≃ Multiplicative M × Q := SemidirectProduct.equivProd
  have : Finite A := Finite.of_injective e e.injective
  let : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  have ha : IsPGroup 2 A := by
    obtain ⟨m, em⟩ := IsAddPGroup.iff_card.mp hm
    obtain ⟨q, eq'⟩ := IsPGroup.iff_card.mp hp
    apply IsPGroup.of_card (n := m + q)
    rw [Nat.card_congr e, Nat.card_prod, Nat.card_congr (toAdd : Multiplicative M ≃ M),
      em, eq', pow_add]
  let z (g : I) := c g - d g
  have mz (g h : I) : z (g * h) = z g + π g • z h := by
    simp only [z, mc, md, smul_sub]
    exact add_sub_add_comm ..
  have z1 : z 1 = 0 := by simpa using (mz 1 1).symm
  let f : I →* A :=
    { toFun := fun g => ⟨ofAdd (z g), π g⟩
      map_one' := SemidirectProduct.ext (congrArg ofAdd z1) (map_one π)
      map_mul' := fun g h => SemidirectProduct.ext (congrArg ofAdd (mz g h)) (map_mul π g h) }
  have cf : Continuous f :=
    (continuous_of_discreteTopology (f := fun x : M × Q => (⟨ofAdd x.1, x.2⟩ : A))).comp
      ((cc.sub cd).prodMk cp)
  let r : Q →* A := SemidirectProduct.inr
  have hr : f τ ∈ r.range := by
    refine ⟨π τ, SemidirectProduct.ext ?_ rfl⟩
    change ofAdd (0 : M) = ofAdd (c τ - d τ)
    rw [eq, sub_self]
  funext g
  have hg := (inertia_generator F L p P odd prime lies).2 τ moved A f cf ha g
  obtain ⟨u, hu⟩ := Subgroup.zpowers_le_of_mem hr hg
  have hx := congrArg (fun x : A => x.left.toAdd) hu
  exact sub_eq_zero.mp hx.symm

end B0198.RamifiedCharacters

