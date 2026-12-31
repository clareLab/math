/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Group.Shrink
public import Mathlib.Data.Fintype.EquivFin
public import Nyll.ProCGroups.ProC.InverseLimits.FiniteQuotients

/-! # Open-normal bases in independent universes -/

public section

namespace ProCGroups.ProC

universe u v

/-- A profinite group has an open-normal basis represented by finite groups in any universe. -/
theorem hasOpenNormalBasisInClassAcrossUniverses_allFinite
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] :
    HasOpenNormalBasisInClassAcrossUniverses (FiniteGroupClass.allFinite.{u}) G := by
  classical
  intro W hW hOne
  obtain ⟨U, hU, hfin⟩ := hasOpenNormalBasisInClass_allFinite W hW hOne
  let Q := G ⧸ (U : Subgroup G)
  let : Finite Q := hfin
  let : Fintype Q := Fintype.ofFinite Q
  let : Small.{u} Q := Small.mk' ((Fintype.equivFin Q).trans Equiv.ulift.symm)
  let : Finite (Shrink.{u} Q) := Finite.of_equiv Q (equivShrink Q)
  exact ⟨U, hU, FiniteGrp.of (Shrink.{u} Q), (inferInstance : Finite (Shrink.{u} Q)),
    ⟨Shrink.mulEquiv⟩⟩

end ProCGroups.ProC
