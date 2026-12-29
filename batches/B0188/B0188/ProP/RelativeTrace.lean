module

public import B0188.ProP.RowModule
public import Mathlib.Algebra.Module.Injective
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section

open B0176 B0183

noncomputable section

namespace B0188

open MonoidAlgebra

universe u v w

variable {k : Type u} [Field k] {Q : Type v} [Group Q] [Fintype Q]

local notation "S" => MonoidAlgebra k Q

variable {V : Type w} [AddCommGroup V] [Module k V] [Module (MonoidAlgebra k Q) V]
  [IsScalarTower k (MonoidAlgebra k Q) V]

def relativeTrace (f : S →ₗ[k] V) : S →ₗ[S] V where
  toFun x := ∑ g : Q, single g (1 : k) • f (single g⁻¹ 1 * x)
  map_add' x y := by simp only [mul_add, map_add, smul_add, Finset.sum_add_distrib]
  map_smul' r x := by
    rw [RingHom.id_apply, smul_eq_mul]
    induction r using induction_linear with
    | zero => simp
    | add r s hr hs =>
      simp only [add_mul, mul_add, add_smul, map_add, smul_add, Finset.sum_add_distrib, hr, hs]
    | single g a =>
      rw [Finset.smul_sum]
      symm
      refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun h => ?_
      simp only [Equiv.coe_mulLeft, mul_inv_rev, ← mul_assoc, single_mul_single, mul_one, one_mul,
        inv_mul_cancel_right, smul_smul]
      have he : single h⁻¹ a = a • single h⁻¹ (1 : k) := by
        rw [smul_single, smul_eq_mul, mul_one]
      rw [he, smul_mul_assoc, map_smul, smul_comm, ← smul_assoc, smul_single,
        smul_eq_mul, mul_one]

theorem injective_of_relativeTrace (p : Module.End k V)
    (hp : ∀ x : V, ∑ g : Q, single g (1 : k) • p (single g⁻¹ (1 : k) • x) = x) :
    Module.Injective S V := by
  apply Module.Baer.injective
  intro I f
  let l : I →ₗ[k] V := p ∘ₗ f.restrictScalars k
  obtain ⟨φ, hφ⟩ := LinearMap.exists_extend (p := I.restrictScalars k) l
  have he (x : I) : φ x.val = p (f x) := LinearMap.congr_fun hφ x
  refine ⟨relativeTrace φ, fun x hx => ?_⟩
  let y : I := ⟨x, hx⟩
  change (∑ g : Q, single g (1 : k) • φ (single g⁻¹ 1 * x)) = f y
  refine Eq.trans ?_ (hp (f y))
  refine Finset.sum_congr rfl fun g _ => ?_
  have h := he (single g⁻¹ (1 : k) • y)
  rw [map_smul] at h
  exact congrArg (fun z => single g (1 : k) • z) h

end B0188
