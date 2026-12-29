module

public import B0187.Statements.Definitions
public import B0062.Elementary.FG
public import B0062.Elementary.PropT

@[expose] public section

namespace B0187

noncomputable section

open Statements GroupApproximation
open B0062.Statements (EL HasPropertyT)

variable {D : Type*} [Ring D] {m n : ℕ}

theorem isFinitelyGeneratedRing_freeAlgebra (m : ℕ) :
    IsFinitelyGeneratedRing (FreeAlgebra ℤ (Fin m)) := by
  classical
  rw [isFinitelyGeneratedRing_iff_finiteType_int]
  refine ⟨⟨(Set.finite_range (FreeAlgebra.ι ℤ : Fin m → FreeAlgebra ℤ (Fin m))).toFinset,
    ?_⟩⟩
  rw [Set.Finite.coe_toFinset]
  exact FreeAlgebra.adjoin_range_ι ℤ (Fin m)

theorem exists_surjective_freeAlgebra (hg : IsGeneratedAsRing m D) :
    ∃ π : FreeAlgebra ℤ (Fin m) →+* D, Function.Surjective π := by
  obtain ⟨g, hg⟩ := hg
  let f := (FreeAlgebra.lift ℤ g).toRingHom
  have he : Subring.closure (Set.range g) ≤ f.range := by
    refine Subring.closure_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨FreeAlgebra.ι ℤ i, FreeAlgebra.lift_ι_apply g i⟩
  rw [hg] at he
  exact ⟨f, fun y => he (Subring.mem_top y)⟩

theorem isGeneratedAsRing_four (hg : IsGeneratedAsRing 2 D) : IsGeneratedAsRing 4 D := by
  obtain ⟨g, hg⟩ := hg
  let f : Fin 4 → D := ![g 0, g 1, 0, 0]
  refine ⟨f, top_unique (hg.ge.trans (Subring.closure_mono ?_))⟩
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩

theorem exists_surjective_elementaryGroup (n : ℕ) (hg : IsGeneratedAsRing m D) :
    ∃ π : EL n (FreeAlgebra ℤ (Fin m)) →* elementaryGroup (Fin n) D,
      Function.Surjective π := by
  obtain ⟨f, hf⟩ := exists_surjective_freeAlgebra hg
  rw [B0062.EL_eq_elementaryGroup]
  exact ⟨elementaryGroupMap f, elementaryGroupMap_surjective_of_surjective f hf⟩

theorem propertyT_and_fg_of_free_quotient {S : Type} [Group S] (hn : 3 ≤ n)
    (f : EL n (FreeAlgebra ℤ (Fin m)) →* S) (hf : Function.Surjective f) :
    HasPropertyT S ∧ Group.FG S := by
  revert hf f
  rw [B0062.EL_eq_elementaryGroup]
  intro f hf
  have hg := isFinitelyGeneratedRing_freeAlgebra m
  have := B0062.elementaryGroup_fg hg hn
  exact ⟨B0062.hasPropertyT_elementaryGroup hg hn f hf, Group.fg_of_surjective hf⟩

theorem elementaryGroup_quotient_properties {S : Type} [Group S] (hg : IsGeneratedAsRing 2 D)
    (φ : elementaryGroup (Fin 5) D →* S) (hφ : Function.Surjective φ) :
    Group.FG S ∧ HasPropertyT S ∧
    (∃ π : EL 5 (FreeAlgebra ℤ (Fin 4)) →* S, Function.Surjective π) ∧
    ∃ π : EL 5 (FreeAlgebra ℤ (Fin 2)) →* S, Function.Surjective π := by
  obtain ⟨π₂, h₂⟩ := exists_surjective_elementaryGroup 5 hg
  obtain ⟨π₄, h₄⟩ := exists_surjective_elementaryGroup 5 (isGeneratedAsRing_four hg)
  obtain ⟨ht, hf⟩ := propertyT_and_fg_of_free_quotient (by decide : 3 ≤ 5) (φ.comp π₂) (hφ.comp h₂)
  exact ⟨hf, ht, ⟨φ.comp π₄, hφ.comp h₄⟩, φ.comp π₂, hφ.comp h₂⟩

end

end B0187
