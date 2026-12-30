module

public import B0192.CrossedProduct.PrimitiveRelator
public import B0192.CrossedProduct.SubgroupCoherence
public import B0192.Tree.FiniteAlphabet

public section

namespace B0192

universe u

theorem isLeftCoherent_groupAlgebra_of_injective {G H : Type*} [Group G] [Group H]
    {k : Type*} [Ring k] (f : H →* G) (hf : Function.Injective f)
    (h : IsLeftCoherent (MonoidAlgebra k G)) : IsLeftCoherent (MonoidAlgebra k H) :=
  isLeftCoherent_of_ringEquiv (MonoidAlgebra.mapDomainRingEquiv k
    (MonoidHom.ofInjective hf).symm) (isLeftCoherent_groupAlgebra_subgroup _ h)

theorem oneRelatorCoherence_iff_finite :
    OneRelatorCoherence.{u} ↔ ∀ (ι k : Type u) [Finite ι] [Field k] (r : FreeGroup ι),
      IsLeftCoherent (MonoidAlgebra k (FreeGroup ι ⧸ Subgroup.normalClosure {r})) := by
  refine ⟨fun h ι k _ _ r => (h ι k r).1, ?_⟩
  intro h ι k _ r
  apply isCoherent_groupAlgebra_of_left
  apply isLeftCoherent_groupAlgebra_iff_fg.mpr
  intro L hl
  obtain ⟨s, w, j, hj, he⟩ := exists_finite_alphabet r L hl
  let e := (MonoidHom.ofInjective hj).symm
  exact isLeftCoherent_groupAlgebra_of_injective (e.toMonoidHom.comp (Subgroup.inclusion he))
    (e.injective.comp (Subgroup.inclusion_injective he)) (h s k w)

theorem oneRelatorCoherence_iff_finite_quotient :
    OneRelatorCoherence.{u} ↔
      ∀ (ι k : Type u) [Finite ι] [Field k] (w : FreeGroup ι), w ≠ 1 →
        (∀ (y : FreeGroup ι) (m : ℕ), 2 ≤ m → w ≠ y ^ m) → ∀ n : ℕ, 0 < n →
          ∃ (F : Type) (_ : Group F) (_ : Finite F)
            (q : (FreeGroup ι ⧸ Subgroup.normalClosure {w ^ n}) →* F),
            Function.Surjective q ∧ orderOf (q (QuotientGroup.mk w)) = n ∧
              IsLeftCoherent (MonoidAlgebra k q.ker) := by
  classical
  rw [oneRelatorCoherence_iff_finite]
  constructor
  · intro h ι k _ _ w hw _ n hn
    obtain ⟨F, fG, fF, q, hs, ho⟩ := finite_quotient_power_relator hw hn
    exact ⟨F, fG, fF, q, hs, ho, isLeftCoherent_groupAlgebra_subgroup q.ker (h ι k _)⟩
  intro h ι k _ _ r
  by_cases hr : r = 1
  · subst r
    exact (oneRelatorCoherence_of_one ι k).1
  obtain ⟨w, n, hw, hn, rfl, he⟩ := exists_nonpower_root hr
  obtain ⟨F, fG, fF, q, _, _, hq⟩ := h ι k w hw he n hn
  exact isLeftCoherent_groupAlgebra_of_finiteIndex q.ker hq

end B0192
