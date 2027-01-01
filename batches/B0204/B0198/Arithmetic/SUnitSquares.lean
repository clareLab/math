module

public import B0198.Arithmetic.LocalSquares

@[expose] public section

namespace B0198.Arithmetic

open NumberField Finset
open scoped Classical

variable {K : Type*} [Field K] [NumberField K]

noncomputable def squareProjection (K : Type*) [Field K] : Kˣ →* SquareClass K :=
  QuotientGroup.mk' _

omit [NumberField K] in
theorem mem_squareProjection_ker (a : Kˣ) :
    a ∈ (squareProjection K).ker ↔ IsSquare a.val := squareClass_one_iff a

omit [NumberField K] in
theorem squareProjection_eq (a b : Kˣ) :
    squareProjection K a = squareProjection K b ↔ IsSquare (a * b).val := by
  rw [← mem_squareProjection_ker, MonoidHom.mem_ker, map_mul, ← eq_inv_iff_mul_eq_one]
  have h := squareClass_sq (squareProjection K b)
  rw [sq] at h
  rw [← eq_inv_iff_mul_eq_one.mpr h]

theorem sUnit_squares (S : Finset (PrimeIdeal K)) :
    (squareProjection K).ker.subgroupOf (sUnits S) =
      (powMonoidHom 2 : sUnits S →* sUnits S).range := by
  ext x
  change (QuotientGroup.mk x.val : SquareClass K) = 1 ↔ _
  rw [QuotientGroup.eq_one_iff]
  change (∃ z : Kˣ, z ^ 2 = x.val) ↔ ∃ z : sUnits S, z ^ 2 = x
  constructor
  · rintro ⟨z, hz⟩
    have hu : z ∈ sUnits S := by
      rw [mem_sUnits]
      intro p hp
      have hh := (mem_sUnits S x.val).mp x.property p hp
      rw [← hz, ← zpow_natCast, ord_zpow] at hh
      omega
    exact ⟨⟨z, hu⟩, Subtype.ext hz⟩
  · rintro ⟨z, rfl⟩
    exact ⟨z.val, rfl⟩

theorem sUnit_square_index (S : Finset (PrimeIdeal K)) :
    (squareProjection K).ker.relIndex (sUnits S) =
      2 ^ (S.card + Fintype.card (InfinitePlace K)) := by
  have : Group.FG (sUnits S) := finiteGenerationSUnits K S
  let G := Additive (sUnits S)
  let f := nsmulAddMonoidHom (α := G) 2
  have ht : (-1 : Kˣ) ∈ sUnits S := by
    rw [mem_sUnits]
    intro p _
    have h := ord_zpow p (-1) 2
    norm_num [ord] at h ⊢
    omega
  let z : f.ker := ⟨Additive.ofMul ⟨-1, ht⟩, by
    change 2 • (Additive.ofMul (⟨-1, ht⟩ : sUnits S)) = 0
    rw [two_nsmul]
    exact Additive.toMul.injective (Subtype.ext (neg_one_mul _ |>.trans (neg_neg _)))⟩
  have hcard : Nat.card f.ker = 2 := by
    rw [Nat.card_eq_two_iff' (0 : f.ker)]
    refine ⟨z, fun e => ?_, fun y hy => ?_⟩
    · have h := congrArg (fun t : f.ker => t.val.toMul.val.val) e
      exact (by norm_num : (-1 : K) ≠ 1) h
    · have hh : y.val.toMul.val.val ^ 2 = 1 := by
        have h : 2 • y.val = 0 := y.property
        rw [two_nsmul] at h
        rw [sq]
        exact congrArg (fun t : G => t.toMul.val.val) h
      rcases sq_eq_one_iff.mp hh with h | h
      · exact False.elim (hy (Subtype.ext (Additive.toMul.injective
          (Subtype.ext (Units.ext h)))))
      · exact Subtype.ext (Additive.toMul.injective (Subtype.ext (Units.ext h)))
  rw [Subgroup.relIndex, sUnit_squares, ← Subgroup.index_toAddSubgroup]
  change f.range.index = _
  have he := index_doubling G
  change f.range.index = Nat.card f.ker * 2 ^ Module.finrank ℤ (Additive (sUnits S)) at he
  rw [he, hcard, sUnitRank, mul_comm, ← pow_succ]
  have := Fintype.card_pos (α := InfinitePlace K)
  congr 1
  omega

end B0198.Arithmetic
