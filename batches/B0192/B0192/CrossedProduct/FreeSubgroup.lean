module

public import B0192.Tree.FreeAction
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.Tactic.Abel

public section

namespace B0192

open MonoidAlgebra

variable {k G M N : Type*} [Field k] [Group G]
  [AddCommGroup M] [Module k M] [Module (MonoidAlgebra k G) M]
  [IsScalarTower k (MonoidAlgebra k G) M] [SMulCommClass k (MonoidAlgebra k G) M]
  [AddCommGroup N] [Module k N] [Module (MonoidAlgebra k G) N]
  [IsScalarTower k (MonoidAlgebra k G) N] [SMulCommClass k (MonoidAlgebra k G) N]

theorem exists_section_of_free_subgroup (H : Subgroup G) [IsFreeGroup H]
    (f : M →ₗ[MonoidAlgebra k G] N) (hf : Function.Surjective f)
    (j : N →ₗ[MonoidAlgebra k G] MonoidAlgebra k G) (hj : Function.Injective j) :
    ∃ t : N →ₗ[k] M, (∀ y, f (t y) = y) ∧
      ∀ h : H, ∀ y, t (of k G h.val • y) = of k G h.val • t y := by
  let u := of k G
  obtain ⟨p, hp⟩ := (j.restrictScalars k).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hj)
  obtain ⟨s, hs⟩ := (f.restrictScalars k).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hf)
  have h₁ (x : N) : p (j x) = x := DFunLike.congr_fun hp x
  have h₂ (x : N) : f (s x) = x := DFunLike.congr_fun hs x
  let d (h : H) (x : MonoidAlgebra k G) := s (p (u h.val * x) - u h.val • p x)
  let e (h : H) (g : G) : Equiv.Perm M :=
    { toFun := fun x => u h.val • x + d h (u g)
      invFun := fun x => u h.val⁻¹ • (x - d h (u g))
      left_inv := fun x => by
        dsimp only
        rw [add_sub_cancel_right, ← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
      right_inv := fun x => by
        dsimp only
        rw [← mul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul, sub_add_cancel] }
  have he (h : H) (g : G) (x : M) : f (e h g x) = p (u (h.val * g)) ↔ f x = p (u g) := by
    change f (u h.val • x + s (p (u h.val * u g) - u h.val • p (u g))) = _ ↔ _
    rw [map_add, map_smul, h₂, map_mul u, ← add_sub_assoc, add_comm, add_sub_assoc,
      add_eq_left, sub_eq_zero]
    constructor
    · intro h'
      have hh := congrArg (fun y : N => u h.val⁻¹ • y) h'
      simpa only [← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul] using hh
    · exact fun h' => congrArg (u h.val • ·) h'
  obtain ⟨b, hb, hb'⟩ := exists_equivariant_section_of_free H
    (fun g x => f x = p (u g)) (fun g => ⟨_, h₂ _⟩) e he
  let T := (MonoidAlgebra.basis G k).constr k b
  have hT (g : G) : T (u g) = b g := (MonoidAlgebra.basis G k).constr_basis k b g
  have hT' (x : MonoidAlgebra k G) : f (T x) = p x := by
    have hh : (f.restrictScalars k).comp T = p := by
      apply (MonoidAlgebra.basis G k).ext
      intro g
      change f (T (u g)) = p (u g)
      rw [hT, hb]
    exact DFunLike.congr_fun hh x
  let t := T.comp (j.restrictScalars k)
  have hg (i : IsFreeGroup.Generators H) (x : MonoidAlgebra k G) :
      let h := IsFreeGroup.of i
      T (u h.val * x) = u h.val • T x + d h x := by
    intro h
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp [d]
    | add x y hx hy =>
      simp only [d, mul_add, map_add, smul_add, hx, hy, map_sub]
      abel
    | single g a =>
      have hh : T (u h.val * u g) = u h.val • T (u g) + d h (u g) := by
        rw [← map_mul, hT, hT]
        exact hb' i g
      rw [show single g a = a • u g by simp [u, of_apply, smul_single], mul_smul_comm,
        map_smul, hh, smul_add, map_smul, smul_comm a (u h.val)]
      simp only [d, mul_smul_comm, map_smul]
      rw [← map_smul s, smul_sub, smul_comm a (u h.val) (p (u g))]
  refine ⟨t, fun y => (hT' (j y)).trans (h₁ y), ?_⟩
  apply freeGroup_induction (fun h : H => ∀ y, t (u h.val • y) = u h.val • t y)
  · simp
  · intro i y
    let h := IsFreeGroup.of i
    change T (j (u h.val • y)) = u h.val • T (j y)
    have hd : d h (j y) = 0 := by
      unfold d
      rw [← smul_eq_mul, ← map_smul, h₁, h₁, sub_self, map_zero]
    rw [map_smul, smul_eq_mul, hg i, hd, add_zero]
  · intro h ih y
    have hh := ih (u h.val⁻¹ • y)
    rw [← mul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul] at hh
    rw [Subgroup.coe_inv, hh, ← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
  · intro a b ha hb y
    rw [Subgroup.coe_mul, map_mul, mul_smul, ha, hb, mul_smul]

end B0192
