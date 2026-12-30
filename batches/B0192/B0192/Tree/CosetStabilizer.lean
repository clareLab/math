module

public import B0192.Tree.Amalgamation
public import B0192.GraphRing.OneRelatorReduction
public import Mathlib.GroupTheory.GroupAction.Quotient

public section

namespace B0192

open MulAction

universe u

variable {G : Type u} [Group G] (L R : Subgroup G)

theorem stabilizer_leftVertex (x : G) :
    stabilizer G (leftVertex L R x) = L.map (MulAut.conj x).toMonoidHom := by
  have he : leftVertex L R x = x • leftVertex L R 1 := by
    change leftVertex L R x = leftVertex L R (x * 1)
    rw [mul_one]
  have hs : stabilizer G (leftVertex L R 1) = L := by
    refine Eq.trans ?_ (stabilizer_quotient L)
    ext g
    simp [leftVertex, mem_stabilizer_iff, QuotientGroup.eq]
  rw [he, stabilizer_smul_eq_stabilizer_map_conj, hs]

theorem stabilizer_rightVertex (x : G) :
    stabilizer G (rightVertex L R x) = R.map (MulAut.conj x).toMonoidHom := by
  have he : rightVertex L R x = x • rightVertex L R 1 := by
    change rightVertex L R x = rightVertex L R (x * 1)
    rw [mul_one]
  have hs : stabilizer G (rightVertex L R 1) = R := by
    refine Eq.trans ?_ (stabilizer_quotient R)
    ext g
    simp [rightVertex, mem_stabilizer_iff, QuotientGroup.eq]
  rw [he, stabilizer_smul_eq_stabilizer_map_conj, hs]

variable {L R}

theorem cosetTree_stabilizer (ht : (cosetGraph L R).IsTree)
    {P : (H : Type u) → [Group H] → Prop}
    (h : ∀ {A B : Type u} [Group A] [Group B], (A ≃* B) → P A → P B)
    (hl : P L) (hr : P R) (x : (cosetTreeAction L R ht).V) : P (stabilizer G x) := by
  change CosetVertex L R at x
  change P (stabilizer G x)
  rcases x with x | x
  · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    change P (stabilizer G (leftVertex L R g))
    rw [stabilizer_leftVertex L R g]
    exact h
      (L.equivMapOfInjective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective) hl
  · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    change P (stabilizer G (rightVertex L R g))
    rw [stabilizer_rightVertex L R g]
    exact h
      (R.equivMapOfInjective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective) hr

theorem cosetTree_locallyIndicable (ht : (cosetGraph L R).IsTree)
    (hl : IsLocallyIndicable L) (hr : IsLocallyIndicable R)
    (hc : IsCyclic ↥(L ⊓ R)) : IsLocallyIndicable G := by
  have he (g : G) :
      IsLocallyCyclic ↥(stabilizer G (leftVertex L R g) ⊓ stabilizer G (rightVertex L R g)) := by
    rw [stabilizer_leftVertex, stabilizer_rightVertex,
      ← Subgroup.map_inf _ _ (MulAut.conj g).toMonoidHom (MulAut.conj g).injective]
    let e := (L ⊓ R).equivMapOfInjective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective
    have := isCyclic_of_surjective e e.surjective
    exact fun _ _ => inferInstance
  apply locallyCyclicCombination G (cosetTreeAction L R ht)
  · apply cosetTree_stabilizer ht
      (P := @IsLocallyIndicable) _ hl hr
    exact fun e h => isLocallyIndicable_of_injective e.symm.toMonoidHom e.symm.injective h
  change ∀ x y, (cosetGraph L R).Adj x y →
    IsLocallyCyclic ↥(stabilizer G x ⊓ stabilizer G y)
  rintro x y ⟨g, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact he g
  · rw [inf_comm]; exact he g

end B0192
