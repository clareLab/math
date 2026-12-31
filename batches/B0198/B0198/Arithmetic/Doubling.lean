module

public import B0198.Arithmetic.Defs
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic

public section

namespace B0198.Arithmetic

open AddSubgroup

variable {G : Type*} [AddCommGroup G]

theorem index_range_torsion (f : G →+ G) (T : AddSubgroup G) [Finite T]
    (h : T.comap f = T) :
    f.range.index = Nat.card f.ker * (f.range ⊔ T).index := by
  have hk : f.ker ≤ T := by
    intro x hx
    rw [← h]
    change f x ∈ T
    rw [AddMonoidHom.mem_ker.mp hx]
    exact T.zero_mem
  have hi : f.range ⊓ T = T.map f := by
    simpa only [h] using (map_comap_eq f T).symm
  have hc := relIndex_mul_card f.range T
  rw [hi] at hc
  have hk' := relIndex_mul_card f.ker T
  rw [relIndex_ker, inf_of_le_left hk] at hk'
  have e : f.range.relIndex T = Nat.card f.ker := by
    have hp : 0 < Nat.card (T.map f) * Nat.card f.ker := hk'.symm ▸ Nat.card_pos
    apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_mul_pos_right hp)
    rw [hc, mul_comm, hk']
  rw [← relIndex_mul_index (show f.range ≤ f.range ⊔ T from le_sup_left),
    relIndex_sup_left, e]

theorem index_doubling (G : Type*) [AddCommGroup G] [Module.Finite ℤ G] :
    (nsmulAddMonoidHom (α := G) 2).range.index =
      Nat.card (nsmulAddMonoidHom (α := G) 2).ker * 2 ^ Module.finrank ℤ G := by
  let T := Submodule.torsion ℤ G
  let f := nsmulAddMonoidHom (α := G) 2
  let q := T.mkQ.toAddMonoidHom
  have hq : Function.Surjective q := T.mkQ_surjective
  have hker : q.ker = T.toAddSubgroup := by
    ext x
    exact Submodule.Quotient.mk_eq_zero T
  have hf : T.toAddSubgroup.comap f = T.toAddSubgroup := by
    rw [← hker]
    ext x
    change q (2 • x) = 0 ↔ q x = 0
    rw [map_nsmul]
    exact ⟨fun h => nsmulAddMonoidHom_injective_of_isTorsionFree
      (M := G ⧸ T) (n := 2) (by decide) (by rw [map_zero]; exact h),
      fun h => by rw [h, smul_zero]⟩
  have : Finite T := Module.finite_of_fg_torsion T Submodule.torsion_isTorsion
  have : Finite T.toAddSubgroup := inferInstanceAs (Finite T)
  have he : f.range.map q = (nsmulAddMonoidHom (α := G ⧸ T) 2).range := by
    ext y
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨q x, (map_nsmul q 2 x).symm⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨x, rfl⟩ := hq y
      exact ⟨f x, ⟨x, rfl⟩, map_nsmul q 2 x⟩
  have e := index_map f.range q
  rw [he, index_range_nsmul, finrank_quotient_eq_of_le_torsion
    (show T ≤ Submodule.torsion ℤ G from le_rfl), hker,
    AddMonoidHom.range_eq_top_of_surjective q hq, index_top, mul_one] at e
  rw [index_range_torsion f T.toAddSubgroup hf, e]

theorem doubling_ker_finite (G : Type*) [AddCommGroup G] [Module.Finite ℤ G] :
    Finite (nsmulAddMonoidHom (α := G) 2).ker := by
  let T := Submodule.torsion ℤ G
  have : Finite T := Module.finite_of_fg_torsion T Submodule.torsion_isTorsion
  have h : (nsmulAddMonoidHom (α := G) 2).ker ≤ T.toAddSubgroup := by
    intro x hx
    refine ⟨⟨2, mem_nonZeroDivisors_of_ne_zero (by decide)⟩, ?_⟩
    change (2 : ℤ) • x = 0
    rw [two_smul, ← two_nsmul]
    exact hx
  exact Finite.of_injective (inclusion h) (inclusion_injective h)

end B0198.Arithmetic
