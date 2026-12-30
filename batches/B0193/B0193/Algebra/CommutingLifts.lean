module

public import B0193.Algebra.CoinvariantVanishing
public import B0193.Algebra.ExteriorImage

public section

namespace B0193

open scoped commutatorElement

theorem commuting_lifts : Statements.CommutingLifts := by
  intro p d hp G X _ _ _ _ _ _ _ _ _ _ _ _ _ π hπ hs e he
  constructor
  · intro hn
    constructor
    · intro g hg
      rw [show g = 1 from hn ((MonoidHom.mem_ker.mp hg).trans π.map_one.symm)]
      exact Subgroup.one_mem _
    · intro u v
      obtain ⟨g, hg⟩ := hs u
      obtain ⟨k, hk⟩ := hs v
      exact ⟨g, k, hg, hk, hn (by rw [map_mul, map_mul, mul_comm])⟩
  rintro ⟨ha, hl⟩
  obtain ⟨ht, k, _, hc, _, hk⟩ := closed_coinvariants p G X π.ker e he
  obtain ⟨B, hb, _⟩ := commutator_descent π k hk hπ hs hc
  let M := X ⧸ conjugationDifferences p e
  have hz (x y : G) : commutatorValue π k x y ∈ (⊥ : Submodule (PadicInt p) M) := by
    obtain ⟨a, b, ea, eb, hab⟩ := hl (π x) (π y)
    rw [← hb, ← ea, ← eb, hb]
    have heq : (⟨⁅a, b⁆, commutator_mem_kernel π _ _⟩ : π.ker) = 1 :=
      Subtype.ext (commutatorElement_eq_one_iff_mul_comm.mpr hab)
    unfold commutatorValue
    rw [heq, map_one]
    exact Submodule.zero_mem _
  apply (coinvariant_vanishing p d G X π hπ hs e he).mpr
  intro g hg
  let z : π.ker := ⟨g, hg⟩
  apply (hk z).mp
  exact show (k z).toAdd = 0 from
    closed_commutator_le π k hπ hc _ Submodule.fg_bot hz z (ha hg)

end B0193
