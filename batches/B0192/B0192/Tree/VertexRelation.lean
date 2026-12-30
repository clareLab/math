module

public import B0192.Tree.KernelTransversal

@[expose] public section

namespace B0192.TreeAction

open MulAction

universe u

variable {P G : Type u} [Group P] [Group G]

structure VertexRelation (T : TreeAction P) (q : P →* G) (v : T.V) (w : P) where
  sectionMap : (stabilizer P v).map q → P
  section_eq : ∀ d, q (sectionMap d) = d.val
  basis : FreeGroup ((stabilizer P v).map q) →* P
  injective : Function.Injective basis
  range_eq : basis.range = q.ker ⊓ stabilizer P v
  basis_eq : ∀ d, basis (FreeGroup.of d) = sectionMap d * w * (sectionMap d)⁻¹

namespace VertexRelation

variable {T : TreeAction P} {q : P →* G} {v : T.V} {w : P} (b : VertexRelation T q v w)

theorem conjugate_range (a : P) :
    ((MulAut.conj a).toMonoidHom.comp b.basis).range =
      q.ker ⊓ stabilizer P (a • v) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    have hm : b.basis y ∈ q.ker ⊓ stabilizer P v := by
      rw [← b.range_eq]
      exact ⟨y, rfl⟩
    refine ⟨Subgroup.Normal.conj_mem _ hm.1 a, ?_⟩
    change (a * b.basis y * a⁻¹) • (a • v) = a • v
    rw [mul_smul, inv_smul_smul, mul_smul, mem_stabilizer_iff.mp hm.2]
  intro hx
  have hm : a⁻¹ * x * a ∈ b.basis.range := by
    rw [b.range_eq]
    change a⁻¹ * x * a ∈ q.ker ∧ a⁻¹ * x * a ∈ stabilizer P v
    refine ⟨?_, ?_⟩
    · have h : x ∈ q.ker := hx.1
      simpa only [inv_inv] using Subgroup.Normal.conj_mem _ h a⁻¹
    rw [mem_stabilizer_iff, mul_smul, mul_smul, mem_stabilizer_iff.mp hx.2, inv_smul_smul]
  obtain ⟨y, hy⟩ := hm
  refine ⟨y, ?_⟩
  change a * b.basis y * a⁻¹ = x
  rw [hy, ← mul_assoc, mul_inv_cancel_left, mul_inv_cancel_right]

theorem exists_sections (hq : Function.Surjective q)
    (R : Set T.V) (hc : ∀ x : T.V, ∃ k : q.ker, ∃ r ∈ R, x = k.val • r) :
    let D := (stabilizer P v).map q
    ∃ (s c : G → P) (z : G → D → G),
      (∀ g, q (s g) = g) ∧ (∀ g, c g • v ∈ R) ∧
      (∀ a, ∃ k : q.ker, k.val • (c (q a) • v) = a • v) ∧
      (∀ g h, c g • v = c h • v → ∃ d, z g d = h) ∧
      ∀ g d, s (z g d) * w * (s (z g d))⁻¹ = c g * b.basis (FreeGroup.of d) * (c g)⁻¹ := by
  intro D
  obtain ⟨u, c, hu, hc', he, hr, ht⟩ := T.exists_kernel_transversal q hq R hc v
  let z (g : G) (d : D) := q (c g) * d.val
  let s (g : G) := c g * b.sectionMap (u g)
  refine ⟨s, c, z, fun g => ?_, hr, fun a => ?_, fun g h hh => ?_, fun g d => ?_⟩
  · unfold s
    rw [map_mul, b.section_eq, he, inv_mul_cancel_right]
  · obtain ⟨t, htv, htq⟩ := (u (q a)).2
    have hm : a * (c (q a) * t)⁻¹ ∈ q.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, map_mul, htq, he, inv_mul_cancel_right,
        mul_inv_cancel]
    refine ⟨⟨_, hm⟩, ?_⟩
    change (a * (c (q a) * t)⁻¹) • (c (q a) • v) = a • v
    rw [mul_smul, mul_inv_rev, mul_smul, inv_smul_smul,
      inv_smul_eq_iff.mpr (mem_stabilizer_iff.mp htv).symm]
  · refine ⟨u h, ?_⟩
    unfold z
    rw [ht g h hh, he, inv_mul_cancel_right]
  have hz : u (z g d) = d := by
    unfold z
    rw [hu, he, ← Subgroup.coe_inv, hu, mul_inv_cancel, one_mul]
  have ha : c (z g d) = c g := by
    unfold z
    rw [hc', he, ← Subgroup.coe_inv, hc']
  simp only [s, ha, hz, b.basis_eq, mul_inv_rev, mul_assoc]

end VertexRelation

end B0192.TreeAction
