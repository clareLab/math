module

public import B0192.Criteria.CommutingSquares.TreeActions

public section

namespace B0192

universe u

open CommutingSquares

variable {G K : Type u} [Group G] [DivisionRing K]

theorem virtualIndicability_and_linnell_of_commuting_squares [IsMulFG G]
    (ht : IsTorsionFreeGroup G) (h : ∀ a b : G, a ^ 2 * b ^ 2 = b ^ 2 * a ^ 2) :
    IsVirtuallyLocallyIndicable G ∧ HasLinnellDivisionRings K G := by
  obtain ⟨N, hn, hf, hc, hs⟩ := exists_abelian_subgroup h
  let p := QuotientGroup.mk' N
  have he : p.ker = N := QuotientGroup.ker_mk' _
  have hh : ∀ a b : p.ker, a * b = b * a := by rw [he]; exact hc
  refine linnell_of_abelian_kernel ht p (QuotientGroup.mk'_surjective _) hh ?_
  intro q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  change p g * p g = 1
  rw [← map_mul, ← pow_two, ← MonoidHom.mem_ker, he]
  exact hs g

theorem commutingSquaresDivision : CommutingSquaresDivision.{u} := by
  intro G _ ht h
  have hs (H : Subgroup G) (a b : H) : a ^ 2 * b ^ 2 = b ^ 2 * a ^ 2 :=
    Subtype.ext (h a.val b.val)
  constructor
  · intro H hf
    let _ : IsMulFG H := hf
    exact exists_abelian_subgroup (hs H)
  intro K _ X
  apply X.hasUniqueLinnell_of_fg
  intro H hf
  let _ : IsMulFG H := hf
  exact (virtualIndicability_and_linnell_of_commuting_squares (K := K)
    (isTorsionFreeGroup_subgroup ht H) (hs H)).2 (X.restrict H)


theorem hasUniqueLinnell_of_commuting_squares {M : Type u} [TopologicalSpace M] (x : M)
    (ht : IsTorsionFreeGroup (FundamentalGroup M x))
    (h : ∀ a b : FundamentalGroup M x, a ^ 2 * b ^ 2 = b ^ 2 * a ^ 2)
    (X : CrossedProduct K (FundamentalGroup M x)) : X.HasUniqueLinnell :=
  (commutingSquaresDivision _ ht h).2 K X


end B0192
