module

public import B0193.Arithmetic.AxisNormKernel
import Mathlib.GroupTheory.QuotientGroup.Basic

public section

open NumberField

namespace B0193

theorem elementary_norm_growth : Statements.ElementaryNormGrowth := by
  intro p hp K Ω _ _ _ _ _ D _ _ _ _ q cq n hi h B hv hA
  let E := axisField q n
  let L := axisField q (n + 1)
  let J := layerKernel p q.ker (axisSubgroup q n)
  let V := layerKernel p q.ker (axisSubgroup q (n + 1))
  obtain ⟨_, u, fe, fl, f, ⟨hf, ⟨e⟩⟩, _⟩ :=
    axis_norm_kernel p K Ω D q cq n hi (n + 1) (Nat.le_succ n)
  let : NumberField E := NumberField.of_module_finite K E
  let : NumberField L := NumberField.of_module_finite K L
  let : Algebra E L := (IntermediateField.inclusion u).toRingHom.toAlgebra
  have hu := (primary_class_norm p E L).1
  obtain ⟨_, _, _, a, ⟨ha, sa, _, he⟩, _⟩ :=
    axis_norm_growth p K Ω D q cq n hi (n + 1) (Nat.le_succ n)
  have eq : a = f := hu.unique ha hf
  subst a
  have kill (x : f.ker) : x ^ p = 1 := by
    change p • Additive.ofMul x = (0 : Additive f.ker)
    obtain ⟨z, hz⟩ := e.surjective (.ofMul x)
    let W := V.comap J.subtype
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective W z
    have hy : p • y ∈ W := (hv _).mpr ⟨y.val, y.property, rfl⟩
    rw [← hz, ← map_nsmul, ← map_nsmul,
      show QuotientAddGroup.mk' W (p • y) = 0 from (QuotientAddGroup.eq_zero_iff _).mpr hy,
      map_zero]
  have hg := he.mpr kill
  refine ⟨u, fe, fl, f, ⟨hf, sa, kill, ?_, hg⟩, fun b hb => hu.unique hb.1 hf⟩
  change Nat.card (PrimaryClasses p L) ≤ p ^ B * Nat.card (PrimaryClasses p E) at hA
  rw [primary_class_order p L, primary_class_order p E, ← hg, pow_add, mul_comm] at hA
  exact (Nat.pow_le_pow_iff_right hp.out.one_lt).mp
    (Nat.le_of_mul_le_mul_right hA (pow_pos hp.out.pos _))

end B0193
