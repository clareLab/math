module

public import B0193.Algebra.ExteriorImage

public section

open scoped commutatorElement

namespace B0193

theorem exterior_sequence : Statements.ExteriorSequence := by
  intro p hp G V M _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ρ hρ hs k hc ht hk
  obtain ⟨B, he, hswap, hz, hadd, hcont⟩ := commutator_descent ρ k hk hρ hs hc
  obtain ⟨f, hf⟩ := exterior_pairing p B hswap hz hadd hcont
  obtain ⟨a, b, ha, hb, ca, cb, hex, hsurj⟩ := abelianization_maps ρ k hk hρ hs hc ht
  have hf' (x y : G) :
      f (exteriorPower.ιMulti (PadicInt p) 2 ![(ρ x).toAdd, (ρ y).toAdd]) =
        commutatorValue ρ k x y := by
    rw [hf]
    exact he x y
  refine ⟨f, a, b, fun x y _ => hf' x y, ha, hb, ca, cb, ?_, hex, hsurj⟩
  intro m
  constructor
  · intro hm
    obtain ⟨z, hz⟩ := ht (.ofAdd m)
    rw [← hz, ha, QuotientGroup.eq_one_iff] at hm
    have hg : (LinearMap.range f).FG := by
      rw [LinearMap.range_eq_map]
      exact Module.Finite.fg_top.map f
    have h := closed_commutator_le ρ k hρ hc _ hg (fun x y => ⟨_, hf' x y⟩) z hm
    rw [hz] at h
    exact h
  · rintro ⟨u, rfl⟩
    refine span_le_abelianization_kernel (p := p) a ca
      (Set.range (f ∘ exteriorPower.ιMulti (PadicInt p) 2)) ?_ _ ?_
    · rintro _ ⟨v, rfl⟩
      obtain ⟨x, hx⟩ := hs (.ofAdd (v 0))
      obtain ⟨y, hy⟩ := hs (.ofAdd (v 1))
      have hd := he x y
      rw [hx, hy] at hd
      rw [Function.comp_apply, hf, show B (v 0) (v 1) = _ from hd]
      unfold commutatorValue
      rw [ofAdd_toAdd, ha, QuotientGroup.eq_one_iff]
      exact Subgroup.le_topologicalClosure _
        (Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y))
    · rw [Set.range_comp, ← Submodule.map_span, exteriorPower.ιMulti_span]
      exact ⟨u, Submodule.mem_top, rfl⟩

end B0193
