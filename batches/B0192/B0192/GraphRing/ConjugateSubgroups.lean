module

public import B0192.GraphRing.Combination
public import B0192.GraphRing.Restriction
public import B0192.Tree.CosetStabilizer
public import B0192.Tree.GroupPushout

@[expose] public section

namespace B0192

open MulAction

universe u

variable {A B C G H K : Type u} [Group A] [Group B] [Group C] [Group G] [Group H]
  [DivisionRing K]

def TreeAction.compHom (T : TreeAction G) (p : H →* G) : TreeAction H where
  V := T.V
  graph := T.graph
  isTree := T.isTree
  action := MulAction.compHom T.V p
  map_adj h := T.map_adj (p h)
  no_inversion h := T.no_inversion (p h)

def conjugateHom (g : G) (l : A →* G) : A →* G := (MulAut.conj g).toMonoidHom.comp l

theorem conjugateHom_range (g : G) (l : A →* G) :
    (conjugateHom g l).range = l.range.map (MulAut.conj g).toMonoidHom := by
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨l a, ⟨a, rfl⟩, rfl⟩
  rintro ⟨_, ⟨a, rfl⟩, rfl⟩
  exact ⟨a, rfl⟩

namespace CrossedProduct

variable (X : CrossedProduct K H) (p : H →* G)

def HasHughesFreeOnConjugates (l : A →* G) : Prop :=
  ∀ g, X.HasHughesFree ((conjugateHom g l).range.comap p)

theorem hasHughesFree_of_tree (T : TreeAction G) (hh : IsLocallyIndicable H)
    (hv : ∀ v : T.V, X.HasHughesFree ((stabilizer G v).comap p)) :
    X.HasHughesFree ⊤ := by
  have hs : ∀ v : (T.compHom p).V, X.HasHughesFree (stabilizer H v) := hv
  choose i hi using hs
  obtain ⟨⟨U, hu⟩, hf⟩ := graphCombination _ _ (T.compHom p) X i hh hi
  exact ⟨_, hf _ hu⟩

theorem hasHughesFree_of_cosetTree {l : A →* G} {r : B →* G}
    (ht : (cosetGraph l.range r.range).IsTree) (hh : IsLocallyIndicable H)
    (hl : X.HasHughesFreeOnConjugates p l) (hr : X.HasHughesFreeOnConjugates p r) :
    X.HasHughesFree ⊤ := by
  apply X.hasHughesFree_of_tree p (cosetTreeAction _ _ ht) hh
  intro v
  change CosetVertex l.range r.range at v
  change X.HasHughesFree ((stabilizer G v).comap p)
  rcases v with v | v
  · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective v
    change X.HasHughesFree ((stabilizer G (leftVertex l.range r.range g)).comap p)
    rw [stabilizer_leftVertex, ← conjugateHom_range]
    exact hl g
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective v
  change X.HasHughesFree ((stabilizer G (rightVertex l.range r.range g)).comap p)
  rw [stabilizer_rightVertex, ← conjugateHom_range]
  exact hr g

theorem hasHughesFree_of_le {L M : Subgroup H} (h : M ≤ L) (hl : X.HasHughesFree L) :
    X.HasHughesFree M := by
  obtain ⟨i, hi⟩ := hl
  obtain ⟨j, hj, _⟩ := hughesFree_restriction _ _ X L M i h hi
  exact ⟨j, hj⟩

theorem hasHughesFreeOnConjugates_of_range_le {l : A →* G} {r : B →* G}
    (h : l.range ≤ r.range) (hr : X.HasHughesFreeOnConjugates p r) :
    X.HasHughesFreeOnConjugates p l := by
  intro g
  apply X.hasHughesFree_of_le _ (hr g)
  rw [conjugateHom_range, conjugateHom_range]
  exact Subgroup.comap_mono (Subgroup.map_mono h)

theorem hasHughesFreeOnConjugates_restrict {l : B →* G} {r : A →* G}
    (N : Subgroup H) (f : N →* B) (g : G) (he : ∀ n : N, conjugateHom g l (f n) = p n)
    (a : C →* B) (ha : (l.comp a).range ≤ r.range)
    (hr : X.HasHughesFreeOnConjugates p r) :
    (X.restrict N).HasHughesFreeOnConjugates f a := by
  intro b
  let M := (conjugateHom b a).range.comap f
  have hm : M.map N.subtype ≤ (conjugateHom (g * l b) r).range.comap p := by
    rintro _ ⟨n, hn, rfl⟩
    obtain ⟨c, hc⟩ := show f n ∈ (conjugateHom b a).range from hn
    obtain ⟨x, hx⟩ := ha (show l (a c) ∈ (l.comp a).range from ⟨c, rfl⟩)
    change p n ∈ (conjugateHom (g * l b) r).range
    refine ⟨x, ?_⟩
    rw [← he, ← hc]
    change g * l b * r x * (g * l b)⁻¹ = g * l (b * a c * b⁻¹) * g⁻¹
    simp only [hx, map_mul, map_inv, mul_inv_rev, mul_assoc]
  obtain ⟨j, hj⟩ := X.hasHughesFree_of_le hm (hr _)
  exact ⟨_, X.isHughesFree_restrictSub N M hj⟩

end CrossedProduct

end B0192
