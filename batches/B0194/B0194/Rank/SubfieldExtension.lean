module

public import B0194.Rank.SubfieldRankBound
public import B0194.Rank.RelativeExtension

@[expose] public noncomputable section

namespace B0194

open MonoidAlgebra

universe u

variable {F G H Q : Type u} [Group F] [Group G] [Group H] [Group Q]
  {p : G →* Q} {K L : Subgroup G} {k : Subfield ℂ}

theorem RelativelyMaximal.agreesOver (h : RelativelyMaximal k L (K.comap L.subtype))
    {s : SylvesterRank (MonoidAlgebra k G)} (hd : ∀ m n A, tauFun k G m n A ≤ s.rank A)
    (he : ∀ m n (A : Mat (MonoidAlgebra k K) m n),
      s.rank (A.map (mapDomain ((↑) : K → G))) = tau k (A.map (mapDomain ((↑) : K → G)))) :
    AgreesOver s L := by
  refine h _ (dominates_subgroup s hd L) ?_
  intro m n A
  let J := K.comap L.subtype
  let f : J →* K := (L.subtype.comp J.subtype).codRestrict K fun x => x.property
  have eq : (A.map (mapDomain ((↑) : J → L))).map (mapDomain ((↑) : L → G)) =
      (A.map (mapDomain f)).map (mapDomain ((↑) : K → G)) := by
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.map_apply]
    induction A i j using MonoidAlgebra.induction_linear with
    | zero => simp only [mapDomain_zero]
    | add x y hx hy => simp only [mapDomain_add, hx, hy]
    | single g c => simp only [mapDomain_single]; rfl
  change s.rank ((A.map (mapDomain ((↑) : J → L))).map (mapDomain ((↑) : L → G))) = _
  rw [← tau_map_subtype k L, eq]
  exact he _ _ _

theorem RelativelyMaximal.trans (h : RelativelyMaximal k G L)
    (ha : RelativelyMaximal k L (K.comap L.subtype)) : RelativelyMaximal k G K := by
  intro s hd he
  refine h s hd ?_
  intro m n A
  rw [tau_map_subtype]
  exact ha.agreesOver hd he m n A

theorem relativelyMaximal_free {α : Type u} (q : G →* FreeGroup α) (k : Subfield ℂ) :
    RelativelyMaximal k G q.ker := by
  intro s hd he m n A
  refine le_antisymm (TreeAction.rank_le_of_agreesOver (T := (freeTree α).comap q)
    ?_ s ?_ A) (hd _ _ _)
  · intro x y _
    rw [freeTree_stab, freeTree_stab, show q.ker.subgroupOf q.ker = ⊤ from
      top_unique fun g _ => g.property]
    intro F _ i hi hr ι _ W t
    exact PPSubspaceOver.selection_surjective hi (MonoidHom.range_eq_top.mp hr) k W t
  intro x
  rw [freeTree_stab]
  intro a b B
  have hh := he a b B
  rw [tau_map_subtype] at hh
  exact hh

structure RelativeExtensionOver (k : Subfield ℂ) (p : G →* Q) (K : Subgroup G) : Prop where
  normal : K.Normal
  le : K ≤ p.ker
  maximal : ∀ (L : Type u) [Group L] (r : L →* G), (∀ x, p (r x) = 1) →
    RelativelyMaximal k L (K.comap r)

def RelativeMaximalityOver (k : Subfield ℂ) (Q : Type u) [Group Q] : Prop :=
  ∀ (G : Type u) [Group G] (p : G →* Q) (K : Subgroup G), RelativeExtensionOver k p K →
    RelativelyMaximal k G K

theorem RelativeExtensionOver.ker (p : G →* Q) (k : Subfield ℂ) :
    RelativeExtensionOver k p p.ker := by
  refine ⟨inferInstance, le_rfl, ?_⟩
  intro L _ r hr
  rw [show p.ker.comap r = ⊤ from top_unique fun g _ => hr g]
  exact relativelyMaximal_of_isCoamenable _ (isCoamenable_of_finiteIndex _) k

theorem RelativeMaximalityOver.comap (h : RelativeMaximalityOver k Q)
    {i : H →* Q} (hi : Function.Injective i) : RelativeMaximalityOver k H := by
  intro G _ p K hp
  apply h G (i.comp p)
  refine ⟨hp.normal, fun x hx => ?_, fun L _ r hr => hp.maximal L r fun y => ?_⟩
  · exact (congrArg i (show p x = 1 from hp.le hx)).trans (map_one i)
  · exact hi ((hr y).trans (map_one i).symm)

theorem RelativeExtensionOver.restrict (h : RelativeExtensionOver k p K) (S : Subgroup Q) :
    RelativeExtensionOver k (comapInclusion p S) (K.comap (S.comap p).subtype) := by
  have := h.normal
  refine ⟨inferInstance, fun x hx => Subtype.ext (h.le hx), ?_⟩
  intro L _ r hr
  exact h.maximal L ((S.comap p).subtype.comp r) fun y => congrArg Subtype.val (hr y)

theorem RelativeExtensionOver.lift (h : RelativeExtensionOver k p K) (r : F →* G)
    {J : Subgroup F} (hn : J.Normal) (hl : J ≤ K.comap r)
    (ht : ∀ (L : Type u) [Group L] (s : L →* F), (∀ x, r (s x) ∈ K) →
      RelativelyMaximal k L (J.comap s)) : RelativeExtensionOver k (p.comp r) J := by
  refine ⟨hn, fun _ hx => h.le (hl hx), ?_⟩
  intro L _ s hs
  have ha := h.maximal L (r.comp s) hs
  exact ha.trans (ht _ (s.comp (K.comap (r.comp s)).subtype) fun x => x.property)

theorem relativeMaximalityOver_subsingleton (k : Subfield ℂ) (H : Type u) [Group H]
    [Subsingleton H] : RelativeMaximalityOver k H := by
  intro G _ p K hp
  exact hp.maximal G (MonoidHom.id G) fun _ => Subsingleton.elim _ _

theorem relativeMaximalityOver_unionClosed (k : Subfield ℂ) :
    UnionClosed.{u} (fun H _ => RelativeMaximalityOver k H) := by
  intro H _ S hs hc h G _ p K hp
  classical
  apply relativelyMaximal_of_local
  intro t
  obtain ⟨L, hl, he⟩ := finite_subset_of_directed_cover S hs hc (t.image p)
  exact ⟨L.comap p, fun g hg => he _ (Finset.mem_image_of_mem p hg),
    h L hl _ _ _ (hp.restrict L)⟩

theorem relativeMaximalityOver_extensionClosed (k : Subfield ℂ) :
    ExtensionClosed.{u} (fun H _ => IsAmenable H) (fun H _ => RelativeMaximalityOver k H) := by
  intro H _ L _ h ha G _ p K hp
  let f := (QuotientGroup.mk' L).comp p
  have hc := isCoamenable_ker_of_isAmenable f (ha.subgroup f.range)
  rw [show f.ker = L.comap p by ext x; exact QuotientGroup.eq_one_iff _] at hc
  exact (relativelyMaximal_of_isCoamenable _ hc k).trans (h _ _ _ (hp.restrict L))

end B0194
