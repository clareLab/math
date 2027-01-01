module

public import B0198.Arithmetic.Doubling
public import B0198.Arithmetic.SUnitRank
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.GroupTheory.IndexNSmul
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic

@[expose] public section

namespace B0199.Moment.Local

open B0198.Arithmetic NumberField AddSubgroup

theorem index_range_nsmul_eq (G : Type*) [AddCommGroup G] [Module.Finite ℤ G] {n : ℕ}
    (hn : n ≠ 0) :
    (nsmulAddMonoidHom (α := G) n).range.index =
      Nat.card (nsmulAddMonoidHom (α := G) n).ker * n ^ Module.finrank ℤ G := by
  let T := Submodule.torsion ℤ G
  let f := nsmulAddMonoidHom (α := G) n
  let q := T.mkQ.toAddMonoidHom
  have hq : Function.Surjective q := T.mkQ_surjective
  have hker : q.ker = T.toAddSubgroup := by
    ext x
    exact Submodule.Quotient.mk_eq_zero T
  have hf : T.toAddSubgroup.comap f = T.toAddSubgroup := by
    rw [← hker]
    ext x
    change q (n • x) = 0 ↔ q x = 0
    rw [map_nsmul]
    exact ⟨fun h => nsmulAddMonoidHom_injective_of_isTorsionFree
      (M := G ⧸ T) hn (by rw [map_zero]; exact h),
      fun h => by rw [h, smul_zero]⟩
  have : Finite T := Module.finite_of_fg_torsion T Submodule.torsion_isTorsion
  have : Finite T.toAddSubgroup := inferInstanceAs (Finite T)
  have he : f.range.map q = (nsmulAddMonoidHom (α := G ⧸ T) n).range := by
    ext y
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨q x, (map_nsmul q n x).symm⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨x, rfl⟩ := hq y
      exact ⟨f x, ⟨x, rfl⟩, map_nsmul q n x⟩
  have e := index_map f.range q
  rw [he, index_range_nsmul, finrank_quotient_eq_of_le_torsion
    (show T ≤ Submodule.torsion ℤ G from le_rfl), hker,
    AddMonoidHom.range_eq_top_of_surjective q hq, index_top, mul_one] at e
  rw [index_range_torsion f T.toAddSubgroup hf, e]

variable {K : Type*} [Field K] [NumberField K]

theorem sUnits_pow_index {p : ℕ} (hp : p.Prime) {ζ : K} (hζ : IsPrimitiveRoot ζ p)
    (S : Finset (PrimeIdeal K)) :
    (nsmulAddMonoidHom (α := Additive (sUnits S)) p).range.index =
      p ^ (S.card + Fintype.card (InfinitePlace K)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Group.FG (sUnits S) := finiteGenerationSUnits K S
  let f := nsmulAddMonoidHom (α := Additive (sUnits S)) p
  have hroot : ∀ u : Kˣ, u ^ p = 1 → u ∈ sUnits S := by
    intro u hu
    rw [mem_sUnits]
    intro r _
    have h := ord_zpow r u p
    rw [zpow_natCast, hu] at h
    have h1 : ord r (1 : Kˣ) = 0 := by simp [ord]
    rw [h1] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (by exact_mod_cast hp.ne_zero)
  let e : f.ker ≃ rootsOfUnity p K :=
    { toFun := fun u => ⟨(Additive.toMul u.1 : sUnits S).1, by
        rw [mem_rootsOfUnity]
        have h : p • u.1 = 0 := u.2
        exact congrArg (fun t : Additive (sUnits S) => ((Additive.toMul t : sUnits S) : Kˣ)) h⟩
      invFun := fun z => ⟨Additive.ofMul ⟨z.1, hroot z.1 ((mem_rootsOfUnity p z.1).mp z.2)⟩, by
        change p • Additive.ofMul _ = 0
        apply Additive.toMul.injective
        exact Subtype.ext ((mem_rootsOfUnity p z.1).mp z.2)⟩
      left_inv := fun u => rfl
      right_inv := fun z => rfl }
  have hcard : Nat.card f.ker = p := by
    rw [Nat.card_congr e]
    exact hζ.card_rootsOfUnity
  have he := index_range_nsmul_eq (Additive (sUnits S)) hp.ne_zero
  change f.range.index = Nat.card f.ker * p ^ Module.finrank ℤ (Additive (sUnits S)) at he
  rw [he, hcard, sUnitRank, ← pow_succ']
  have := Fintype.card_pos (α := InfinitePlace K)
  congr 1
  omega

end B0199.Moment.Local
