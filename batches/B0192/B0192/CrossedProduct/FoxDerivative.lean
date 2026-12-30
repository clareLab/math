module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.Tactic.Abel

public section

namespace B0192

open MonoidAlgebra

variable {ι k G M : Type*} [Field k] [Group G] [AddCommGroup M]
  [Module (MonoidAlgebra k G) M] (p : FreeGroup ι →* G)

theorem exists_fox_derivative (v : ι → M) :
    ∃ d : FreeGroup ι → M, d 1 = 0 ∧ (∀ i, d (FreeGroup.of i) = v i) ∧
      ∀ a b, d (a * b) = d a + of k G (p a) • d b := by
  let u := (of k G).comp p
  let t (i : ι) : Equiv.Perm M :=
    { toFun := fun x => v i + u (FreeGroup.of i) • x
      invFun := fun x => u (FreeGroup.of i)⁻¹ • (x - v i)
      left_inv := fun x => by
        dsimp only
        rw [add_sub_cancel_left, ← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
      right_inv := fun x => by
        dsimp only
        rw [← mul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]
        abel }
  let f := FreeGroup.lift t
  have ht (i) : f (FreeGroup.of i) = t i := FreeGroup.lift_apply_of
  have h (a) (x : M) : f a x = f a 0 + u a • x := by
    induction a generalizing x with
    | one => simp
    | of i =>
      rw [ht]
      change _ = (v i + u (FreeGroup.of i) • (0 : M)) + _
      rw [smul_zero, add_zero]
      rfl
    | inv_of i _ =>
      rw [map_inv, ht]
      change u (FreeGroup.of i)⁻¹ • (x - v i) =
        u (FreeGroup.of i)⁻¹ • (0 - v i) + u (FreeGroup.of i)⁻¹ • x
      rw [← smul_add, sub_add_eq_add_sub, zero_add]
    | mul a b ha hb =>
      rw [map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ha, ha (f b 0), hb x,
        smul_add, map_mul, mul_smul, add_assoc]
  refine ⟨fun a => f a 0, by simp, fun i => ?_, fun a b => ?_⟩
  · dsimp only
    rw [ht]
    change v i + u (FreeGroup.of i) • (0 : M) = _
    rw [smul_zero, add_zero]
  · dsimp only
    rw [map_mul, Equiv.Perm.mul_apply]
    exact h a _

variable {p} {d : FreeGroup ι → M}
  (h1 : d 1 = 0) (hd : ∀ a b, d (a * b) = d a + of k G (p a) • d b)

include h1 hd

theorem fox_derivative_inv (a : FreeGroup ι) : d a⁻¹ = -(of k G (p a⁻¹) • d a) := by
  have h := hd a⁻¹ a
  rw [inv_mul_cancel, h1] at h
  exact eq_neg_iff_add_eq_zero.mpr h.symm

theorem fox_derivative_congr {r : Set (FreeGroup ι)} (hp : p.ker = Subgroup.normalClosure r)
    {P : Submodule (MonoidAlgebra k G) M} (hr : ∀ a ∈ r, d a ∈ P)
    {x y : FreeGroup ι} (h : p x = p y) : d x - d y ∈ P := by
  let N : Subgroup (FreeGroup ι) :=
    { carrier := {a | p a = 1 ∧ d a ∈ P}
      one_mem' := ⟨map_one p, by rw [h1]; exact P.zero_mem⟩
      mul_mem' := fun {a b} ha hb =>
        ⟨by rw [map_mul, ha.1, hb.1, mul_one],
          by rw [hd]; exact P.add_mem ha.2 (P.smul_mem _ hb.2)⟩
      inv_mem' := fun {a} ha =>
        ⟨by rw [map_inv, ha.1, inv_one],
          by rw [fox_derivative_inv h1 hd]; exact P.neg_mem (P.smul_mem _ ha.2)⟩ }
  have hn : N.Normal := by
    constructor
    intro a ha b
    have ha' : p a = 1 := ha.1
    refine ⟨by rw [map_mul, map_mul, ha', mul_one, map_inv, mul_inv_cancel], ?_⟩
    change d (b * a * b⁻¹) ∈ P
    have hb := hd b b⁻¹
    rw [mul_inv_cancel, h1] at hb
    rw [hd, hd, map_mul, ha', mul_one, add_right_comm, ← hb]
    exact P.add_mem P.zero_mem (P.smul_mem _ ha.2)
  have hl : p.ker ≤ N := by
    rw [hp]
    apply Subgroup.normalClosure_le_normal
    exact fun a ha => ⟨MonoidHom.mem_ker.mp (hp.symm ▸ Subgroup.subset_normalClosure ha), hr a ha⟩
  have hxy : d (x * y⁻¹) ∈ P := (hl (show x * y⁻¹ ∈ p.ker by
    rw [MonoidHom.mem_ker, map_mul, h, map_inv, mul_inv_cancel])).2
  have hy := hd y y⁻¹
  rw [mul_inv_cancel, h1] at hy
  have hz : of k G (p y) • d y⁻¹ = -d y := eq_neg_iff_add_eq_zero.mpr (by rw [add_comm, ← hy])
  rw [hd, h, hz, ← sub_eq_add_neg] at hxy
  exact hxy

end B0192
