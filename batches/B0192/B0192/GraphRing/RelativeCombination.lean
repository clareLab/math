module

public import B0192.GraphRing.ConjugateSubgroups

@[expose] public section

namespace B0192

universe u

variable {A B C G D H K : Type u} [Group A] [Group B] [Group C] [Group G] [Group D]
  [Group H] [DivisionRing K]

def RelativeCombination (l : A →* G) (r : B →* G) : Prop :=
  ∀ (H K : Type u) [Group H] [DivisionRing K] (p : H →* G) (X : CrossedProduct K H),
    IsLocallyIndicable H → X.HasHughesFreeOnConjugates p l →
    X.HasHughesFreeOnConjugates p r → X.HasHughesFree ⊤

variable {l : A →* G} {r : B →* G}

theorem RelativeCombination.symm (h : RelativeCombination l r) : RelativeCombination r l :=
  fun H K _ _ p X hh hr hl => h H K p X hh hl hr

theorem relativeCombination_of_cosetTree (ht : (cosetGraph l.range r.range).IsTree) :
    RelativeCombination l r :=
  fun _ _ _ _ p X hh hl hr => X.hasHughesFree_of_cosetTree p ht hh hl hr

theorem RelativeCombination.comp {a : C →* A} {b : D →* A}
    (h : RelativeCombination a b) (hl : Function.Injective l)
    (X : CrossedProduct K H) (p : H →* G) (hh : IsLocallyIndicable H)
    (ha : X.HasHughesFreeOnConjugates p (l.comp a))
    (hb : X.HasHughesFreeOnConjugates p (l.comp b)) :
    X.HasHughesFreeOnConjugates p l := by
  intro g
  let t := conjugateHom g l
  let N := t.range.comap p
  let s := (p.comp N.subtype).codRestrict t.range (fun n => n.2)
  have ht : Function.Injective t := (MulAut.conj g).injective.comp hl
  let e := MonoidHom.ofInjective ht
  let f := e.symm.toMonoidHom.comp s
  have he (n : N) : conjugateHom g l (f n) = p n :=
    congrArg Subtype.val (e.apply_symm_apply (s n))
  apply X.hasHughesFree_of_restrict N
  exact h N K f (X.restrict N)
    (isLocallyIndicable_of_injective N.subtype N.subtype_injective hh)
    (X.hasHughesFreeOnConjugates_restrict p N f g he a le_rfl ha)
    (X.hasHughesFreeOnConjugates_restrict p N f g he b le_rfl hb)

theorem IsGroupPushout.relativeCombination {i : C →* A} {j : C →* B}
    (h : IsGroupPushout i j l r) (hi : Function.Injective i) (hj : Function.Injective j)
    (a : D →* A) (ha : RelativeCombination i a) :
    RelativeCombination r (l.comp a) := by
  intro H K _ _ p X hh hr hx
  have he : (l.comp i).range ≤ r.range := by
    rintro _ ⟨c, rfl⟩
    exact ⟨j c, (h.eq c).symm⟩
  have hy := X.hasHughesFreeOnConjugates_of_range_le p he hr
  exact X.hasHughesFree_of_cosetTree p h.isTree hh
    (ha.comp (h.injective hi hj).1 X p hh hy hx) hr

theorem hasHughesFreeOnConjugates_id (X : CrossedProduct K G) (hl : Function.Injective l)
    (ha : IsHughesFreeEmbeddable A) :
    X.HasHughesFreeOnConjugates (MonoidHom.id G) l := by
  intro g
  have ht : Function.Injective (conjugateHom g l) := (MulAut.conj g).injective.comp hl
  have hg := isHughesFreeEmbeddable_of_mulEquiv (MonoidHom.ofInjective ht) ha
  change X.HasHughesFree (conjugateHom g l).range
  exact X.hasHughesFree_of_restrict _ (hg.2 K (X.restrict _))

theorem hasHughesFreeOnConjugates_subtype (L : Subgroup G) (X : CrossedProduct K L)
    (hl : Function.Injective l) (ha : IsHereditarilyHughesFreeEmbeddable A) :
    X.HasHughesFreeOnConjugates L.subtype l := by
  intro g
  let t := conjugateHom g l
  let M := t.range.comap L.subtype
  let s := (L.subtype.comp M.subtype).codRestrict t.range (fun m => m.2)
  have hs : Function.Injective s := fun _ _ h =>
    Subtype.ext (Subtype.ext (congrArg (fun z : t.range => z.val) h))
  have ht : Function.Injective t := (MulAut.conj g).injective.comp hl
  have hg := isHereditarilyHughesFreeEmbeddable_of_mulEquiv (MonoidHom.ofInjective ht) ha
  have hm := isHughesFreeEmbeddable_of_mulEquiv (MonoidHom.ofInjective hs).symm (hg _)
  exact X.hasHughesFree_of_restrict M (hm.2 K (X.restrict M))

theorem RelativeCombination.embeddable (h : RelativeCombination l r)
    (hl : Function.Injective l) (hr : Function.Injective r) (hg : IsLocallyIndicable G)
    (ha : IsHughesFreeEmbeddable A) (hb : IsHughesFreeEmbeddable B) :
    IsHughesFreeEmbeddable G :=
  ⟨hg, fun K _ X => h G K (MonoidHom.id G) X hg
    (hasHughesFreeOnConjugates_id X hl ha) (hasHughesFreeOnConjugates_id X hr hb)⟩

theorem RelativeCombination.hereditarily_embeddable (h : RelativeCombination l r)
    (hl : Function.Injective l) (hr : Function.Injective r) (hg : IsLocallyIndicable G)
    (ha : IsHereditarilyHughesFreeEmbeddable A)
    (hb : IsHereditarilyHughesFreeEmbeddable B) :
    IsHereditarilyHughesFreeEmbeddable G := by
  intro L
  have hh := isLocallyIndicable_of_injective L.subtype L.subtype_injective hg
  exact ⟨hh, fun K _ X => h L K L.subtype X hh
    (hasHughesFreeOnConjugates_subtype L X hl ha)
    (hasHughesFreeOnConjugates_subtype L X hr hb)⟩

end B0192
