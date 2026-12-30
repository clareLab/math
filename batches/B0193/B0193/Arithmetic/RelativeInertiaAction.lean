module

public import B0193.Arithmetic.AbsoluteInertia
public import B0193.Arithmetic.OrdinaryConjugation
import Mathlib.RingTheory.Ideal.Pointwise

public section

open scoped Pointwise

namespace B0193

theorem relative_inertia_action : Statements.RelativeInertiaAction := by
  intro p d hp K Ω _ _ _ _ _ π _ J _ _ G W w P hP g h x hx
  let S := relativeRelations π J
  let N := abelianProPKernel p S
  let q := QuotientGroup.mk' N
  have he (y : J) (hy : y ∈ S) : q y = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_iInf.mpr fun i => i.property.2.2.1 hy)
  have hc (t : G) : π (MulAut.conjNormal t x).val = π x.val := by
    change π (t * x.val * t⁻¹) = _
    rw [map_mul, map_mul, map_inv, mul_comm (π t), mul_inv_cancel_right]
  have hi (t : G) : (MulAut.conjNormal t x).val ∈ (t • P).inertia G := by
    rw [Ideal.inertia_smul]
    exact ⟨x.val, hx, rfl⟩
  apply congrArg Additive.ofMul
  change q (MulAut.conjNormal g x) = q x
  rcases h with hz | ⟨j, t, ht, rfl⟩
  · have hπ : π x.val = 1 := by
      have hm : π x.val ∈ (P.inertia G ⊓ J).map π := ⟨_, ⟨hx, x.property⟩, rfl⟩
      rw [hz] at hm
      exact hm
    rw [he x ⟨hπ, Or.inl ((absolute_inertia K Ω P).2.2.2 hx)⟩]
    exact he _ ⟨(hc g).trans hπ, ordinary_conjugation K Ω x.val g
      (Or.inl ((absolute_inertia K Ω P).2.2.2 hx))⟩
  · let y := MulAut.conjNormal t x
    have hy : y.val ∈ P.inertia G := by
      have h := hi t
      rwa [show t • P = P from ht] at h
    have hm : y * x⁻¹ ∈ S := by
      refine ⟨?_, Or.inl ((absolute_inertia K Ω P).2.2.2
        ((P.inertia G).mul_mem hy ((P.inertia G).inv_mem hx)))⟩
      change π (y.val * x.val⁻¹) = 1
      rw [map_mul, map_inv, show π y.val = π x.val from hc t, mul_inv_cancel]
    have eq := he _ hm
    rw [map_mul, map_inv, mul_inv_eq_one] at eq
    have hj : MulAut.conjNormal (j.val * t) x = j * y * j⁻¹ := by
      apply Subtype.ext
      change j.val * t * x.val * (j.val * t)⁻¹ = j.val * (t * x.val * t⁻¹) * j.val⁻¹
      simp only [mul_inv_rev, mul_assoc]
    rw [hj, map_mul, map_mul, map_inv, mul_comm (q j), mul_inv_cancel_right, eq]

end B0193
