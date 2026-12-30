module

public import B0193.Algebra.CommutingLifts

public section

namespace B0193

theorem subgroup_abelianization : Statements.SubgroupAbelianization := by
  intro p d hp G X _ _ _ _ _ _ _ _ _ _ _ _ _ π hπ hs e he I hI
  let D := (commutator G).topologicalClosure
  let q := QuotientGroup.mk' D
  have hd : D ≤ π.ker := by
    refine Subgroup.topologicalClosure_minimal _ ?_ (closed_kernel π hπ)
    rw [commutator_def]
    exact Subgroup.commutator_le.mpr fun x _ y _ => commutator_mem_kernel π x y
  constructor
  · intro h
    apply (commuting_lifts p d G X π hπ hs e he).mpr
    constructor
    · intro g hg
      obtain ⟨i, hi⟩ := h (q g)
      change q i.val = q g at hi
      have hgi : i.val * g⁻¹ ∈ D := (QuotientGroup.eq_one_iff _).mp
        (show q (i.val * g⁻¹) = 1 by rw [map_mul, map_inv, hi, mul_inv_cancel])
      have hi' : i = 1 := by
        apply hI.1
        rw [map_one]
        exact (mul_inv_eq_one.mp (by
          rw [← map_inv, ← map_mul]
          exact hd hgi) : π i.val = π g).trans (MonoidHom.mem_ker.mp hg)
      change q i.val = q g at hi
      rw [hi', Subgroup.coe_one, map_one] at hi
      exact (QuotientGroup.eq_one_iff _).mp hi.symm
    · intro u v
      obtain ⟨i, hi⟩ := hI.2 u
      obtain ⟨j, hj⟩ := hI.2 v
      have heq : i * j = j * i := hI.1 (by rw [map_mul, map_mul, mul_comm])
      exact ⟨i.val, j.val, hi, hj, congrArg Subtype.val heq⟩
  · intro h z
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective D z
    obtain ⟨i, hi⟩ := hI.2 (π g)
    exact ⟨i, congrArg q (h hi)⟩

end B0193
