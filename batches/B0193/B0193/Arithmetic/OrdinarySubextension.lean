module

public import B0193.Arithmetic.OrdinaryRelationsRestriction
public import B0193.Algebra.AbelianProPQuotient
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.GroupTheory.Abelianization.Defs

public section

namespace B0193

theorem ordinary_subextension : Statements.OrdinarySubextension := by
  intro p hp K Ω _ _ _ _ _ E _ _
  let G := Ω ≃ₐ[K] Ω
  let D := E ≃ₐ[K] E
  let f : G →* D := AlgEquiv.restrictNormalHom E
  let S := ordinaryRelations K Ω
  let N := abelianProPKernel p S
  have hf : Function.Surjective f := AlgEquiv.restrictNormalHom_surjective Ω
  have ho : IsOpen (f.ker : Set G) := by
    rw [show f.ker = E.fixingSubgroup from E.restrictNormalHom_ker]
    exact E.fixingSubgroup_isOpen
  have hr : f '' S = ordinaryRelations K E := (ordinary_relations_restriction K Ω E).2
  rw [← E.restrictNormalHom_ker, ← hr]
  constructor
  · intro hn
    obtain ⟨_, hs, _, _, he⟩ := abelian_pro_p_quotient p G S
    obtain ⟨n, hpow⟩ := he f.ker ho hn
    let u := QuotientGroup.lift N f hn
    have hu : Function.Surjective u := by
      intro y
      obtain ⟨x, rfl⟩ := hf y
      exact ⟨QuotientGroup.mk x, rfl⟩
    refine ⟨hu.isMulCommutative, ?_, ?_⟩
    · intro y
      obtain ⟨x, rfl⟩ := hf y
      exact ⟨n, (map_pow f x _).symm.trans (MonoidHom.mem_ker.mp (hpow x))⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact MonoidHom.mem_ker.mp (hn (hs hx))
  · rintro ⟨hc, hD, hs⟩
    obtain ⟨n, hn⟩ := hD.exists_card_eq
    intro g hg
    refine Subgroup.mem_iInf.mp hg ⟨f.ker, ho, Group.Abelianization.commutator_le_ker f,
      fun x hx => MonoidHom.mem_ker.mpr (hs _ ⟨x, hx, rfl⟩), n, fun x => ?_⟩
    rw [MonoidHom.mem_ker, map_pow, ← hn]
    exact pow_card_eq_one'

end B0193
