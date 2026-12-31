module

public import B0198.Cohomology.TameStageCoordinates
public import Nyll.JannsenWingberg.Arithmetic.AbsoluteWildImageProP
public import Nyll.JannsenWingberg.Arithmetic.LocalTameComparison
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.GroupTheory.PGroup

public section

namespace B0198.Cohomology

open JannsenWingberg SchemeTheory

theorem odd_index_of_pro_p {p : ℕ} [Fact p.Prime] (hp : Odd p)
    {G : Type} [Group G] [TopologicalSpace G]
    (h : ProCGroups.ProC.HasPGroupOpenNormalBasis p G)
    (U : Subgroup G) (hu : IsOpen (U : Set G)) : Odd U.index := by
  obtain ⟨V, hv, hV⟩ := h (U : Set G) hu U.one_mem
  have : Finite (G ⧸ V.toSubgroup) := hV.1
  have hg : IsPGroup p (G ⧸ V.toSubgroup) := hV.2
  obtain ⟨m, hm⟩ := hg.exists_card_eq
  have hidx : V.toSubgroup.index = p ^ m := hm
  exact (hp.pow (n := m)).of_dvd_nat
    ((Subgroup.index_dvd_of_le (show V.toSubgroup ≤ U from hv)).trans hidx.dvd)

theorem tame_of_local_ring (A K : Type)
    [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field K] [CharZero K] [Algebra A K] [IsFractionRing A K]
    [IsLocalRing (normalizationCommAlgCat A (AlgebraicClosure K)).carrier]
    [Fintype (IsLocalRing.ResidueField A)]
    (hp : ringChar (IsLocalRing.ResidueField A) ≠ 2) : HasTameQuotient K := by
  let L := AlgebraicClosure K
  let Q := IsLocalRing.maximalIdeal (normalizationCommAlgCat A L).carrier
  let k := IsLocalRing.ResidueField A
  let p := ringChar k
  let q := Fintype.card k
  have prime : p.Prime := CharP.char_is_prime k _
  have : Fact p.Prime := ⟨prime⟩
  have hq : Odd q := Nat.odd_iff.mpr (FiniteField.odd_card_of_char_ne_two hp)
  have hq1 : 1 < q := Fintype.one_lt_card
  obtain ⟨e, _, _, _⟩ := LocalTame.exists_markedTameEquiv A K L Q
  let r := LocalTame.projection A K L Q
  let π := e.symm.toMonoidHom.comp r.toMonoidHom
  have hk : π.ker = LocalTame.wildSubgroup A K L Q := by
    ext g
    change e.symm (r g) = 1 ↔ _
    rw [← map_one e.symm, e.symm.injective.eq_iff]
    exact QuotientGroup.eq_one_iff _
  have ho : ∀ U : Subgroup π.ker, IsOpen (U : Set π.ker) → Odd U.index := by
    rw [hk]
    exact odd_index_of_pro_p (prime.odd_of_ne_two hp)
      (normalizationWildImage_hasPGroupOpenNormalBasis A K L Q p)
  refine ⟨JannsenWingberg.TamePresentation.Carrier q, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, π,
    e.symm.continuous.comp r.continuous_toFun,
    e.symm.surjective.comp (LocalTame.projection_surjective A K L Q), ho,
    _, _, q, hq, ?_, tame_stage_coordinates hq1 hq⟩
  exact mul_inv_eq_iff_eq_mul.mp (JannsenWingberg.TamePresentation.relation q)

end B0198.Cohomology
