module

public import B0192.CrossedProduct.DirectedUnion
public import B0192.GraphRing.OneRelatorReduction
public import B0192.Tree.FiniteAlphabet

public section

namespace B0192

universe u

variable {G D : Type u} [Group G] [Group D]

theorem isTorsionFreeGroup_of_injective (f : D →* G) (hf : Function.Injective f)
    (h : IsTorsionFreeGroup G) : IsTorsionFreeGroup D := by
  intro x hx
  obtain ⟨n, hn, he⟩ := isOfFinOrder_iff_pow_eq_one.mp hx
  apply hf
  rw [map_one]
  exact h _ (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, by rw [← map_pow, he, map_one]⟩)

theorem isHereditarilyHughesFreeEmbeddable_iff_fg :
    IsHereditarilyHughesFreeEmbeddable G ↔
      ∀ L : Subgroup G, L.FG → IsHughesFreeEmbeddable L := by
  refine ⟨fun h L _ => h L, fun h L => ?_⟩
  apply isHughesFreeEmbeddable_of_cofinal
  intro M hm
  let _ : IsMulFG M := hm
  have hf : (M.map L.subtype).FG :=
    IsMulFG.of_surjective _ (L.subtype.subgroupMap_surjective M)
  exact ⟨M, le_rfl, isHughesFreeEmbeddable_of_mulEquiv
    (M.equivMapOfInjective L.subtype L.subtype_injective).symm (h _ hf)⟩

theorem oneRelatorEmbedding_iff_finite_nonpower :
    OneRelatorEmbedding.{u} ↔
      ∀ (ι : Type u) [Finite ι] (w : FreeGroup ι), w ≠ 1 →
        (∀ (y : FreeGroup ι) (m : ℕ), 2 ≤ m → w ≠ y ^ m) →
        IsTorsionFreeGroup (FreeGroup ι ⧸ Subgroup.normalClosure {w}) →
          IsHereditarilyHughesFreeEmbeddable (FreeGroup ι ⧸ Subgroup.normalClosure {w}) := by
  classical
  refine ⟨fun h ι _ w _ _ => h ι w, ?_⟩
  intro h ι r ht
  apply isHereditarilyHughesFreeEmbeddable_iff_fg.mpr
  intro L hl
  obtain ⟨s, w, j, hj, he⟩ := exists_finite_alphabet r L hl
  have ht' := isTorsionFreeGroup_of_injective j hj ht
  have hs : IsHereditarilyHughesFreeEmbeddable
      (FreeGroup s ⧸ Subgroup.normalClosure {w}) := by
    by_cases hw : w = 1
    · subst w
      exact fun M => (lewin_subgroups_of_retraction (r := (1 : FreeGroup s))
        (MonoidHom.id _) rfl (fun _ => rfl) M).isHughesFreeEmbeddable
    refine h s w hw ?_ ht'
    rintro y m hm rfl
    exact not_torsionFree_power_relator (fun hy => hw (by rw [hy, one_pow])) hm ht'
  let e := (MonoidHom.ofInjective hj).symm
  let f := e.toMonoidHom.comp (Subgroup.inclusion he)
  have hf : Function.Injective f := e.injective.comp (Subgroup.inclusion_injective he)
  exact isHughesFreeEmbeddable_of_mulEquiv (MonoidHom.ofInjective hf).symm (hs _)

end B0192
