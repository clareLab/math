module

public import B0193.Statements.Main

public section

namespace B0193

theorem decomposition_cosets : Statements.DecompositionCosets := by
  intro G D X _ _ _ q _ x H hk hi g k
  let J := (MulAction.stabilizer G x).map q
  rw [QuotientGroup.eq]
  constructor
  · rintro ⟨s, hs, he⟩
    have hu : k * (g * s)⁻¹ ∈ q.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, map_mul, he, mul_inv_cancel_left,
        mul_inv_cancel]
    refine ⟨⟨_, hk hu⟩, ?_⟩
    change k • x = (k * (g * s)⁻¹) • (g • x)
    have h : (g * s) • x = g • x := by rw [mul_smul, MulAction.mem_stabilizer_iff.mp hs]
    rw [mul_smul, ← h, inv_smul_smul]
  · rintro ⟨h, he⟩
    have hs : (h.val * g)⁻¹ * k ∈ MulAction.stabilizer G x := by
      rw [MulAction.mem_stabilizer_iff, mul_smul, he, ← mul_smul h.val, inv_smul_smul]
    have hm : q ((h.val * g)⁻¹ * k) ∈ J := ⟨_, hs, rfl⟩
    have hu := J.mul_mem (hi (show q h.val ∈ H.map q from ⟨_, h.property, rfl⟩)) hm
    rwa [map_mul, map_inv, map_mul, mul_comm (q h.val) (q g), mul_inv_rev,
      ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul] at hu

end B0193
