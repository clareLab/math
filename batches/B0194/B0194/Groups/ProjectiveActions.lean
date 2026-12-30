module

public import B0194.Groups.CentralTransfer

@[expose] public noncomputable section

namespace B0194

universe u

variable {G F : Type u} [Group G] [Group F]

def HasFiniteStabilizerImages (q : G →* F) : Prop :=
  ∃ (n : ℕ) (T : Fin n → TreeAction G), ∀ L : Subgroup G,
    (∀ i, ∃ v, L ≤ (T i).stab v) → Finite (L.map q)

theorem hasFiniteStabilizerImages_of_finite (q : G →* F) [Finite q.range] :
    HasFiniteStabilizerImages q := by
  refine ⟨0, Fin.elim0, fun L _ => ?_⟩
  have he : L.map q ≤ q.range := by
    rintro _ ⟨g, _, rfl⟩
    exact ⟨g, rfl⟩
  exact Finite.of_injective (Subgroup.inclusion he) (Subgroup.inclusion_injective he)

theorem hasFiniteStabilizerImages_of_range (q : G →* F)
    (h : HasFiniteStabilizerImages (MonoidHom.id q.range)) :
    HasFiniteStabilizerImages q := by
  obtain ⟨n, T, ht⟩ := h
  refine ⟨n, fun i => (T i).comap q.rangeRestrict, fun L hl => ?_⟩
  let S := L.map q.rangeRestrict
  have hs : ∀ i, ∃ v, S ≤ (T i).stab v := by
    intro i
    obtain ⟨v, hv⟩ := hl i
    refine ⟨v, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hv hx
  have hf := ht S hs
  rw [Subgroup.map_id] at hf
  let j : S → L.map q := fun a => ⟨a.val.val, by
    obtain ⟨g, hg, he⟩ := a.property
    exact ⟨g, hg, congrArg Subtype.val he⟩⟩
  apply Finite.of_surjective j
  rintro ⟨_, g, hg, rfl⟩
  exact ⟨⟨q.rangeRestrict g, g, hg, rfl⟩, rfl⟩

theorem classQ_of_finitely_generated (h : ∀ L : Subgroup G, L.FG → ClassQ L) : ClassQ G := by
  refine classQ_unionClosed G {L | L.FG} ?_ ?_ h
  · intro L hl M hm
    obtain ⟨s, rfl, hs⟩ := (Subgroup.fg_iff L).mp hl
    obtain ⟨t, rfl, ht⟩ := (Subgroup.fg_iff M).mp hm
    exact ⟨Subgroup.closure (s ∪ t), (Subgroup.fg_iff _).mpr ⟨_, rfl, hs.union ht⟩,
      Subgroup.closure_mono Set.subset_union_left, Subgroup.closure_mono Set.subset_union_right⟩
  · intro g
    exact ⟨Subgroup.closure {g}, (Subgroup.fg_iff _).mpr ⟨_, rfl, Set.finite_singleton _⟩,
      Subgroup.subset_closure (Set.mem_singleton g)⟩

section Family

variable {ι : Type} [Fintype ι] {B : ι → Type u} [∀ i, Group (B i)]
  (q : ∀ i, G →* B i) (ht : IsTorsionFree G)
  (hc : ∀ g, (∀ i, q i g = 1) → g ∈ Subgroup.center G)

include ht hc

theorem classQ_of_finite_stabilizer_images (h : ∀ i, HasFiniteStabilizerImages (q i)) :
    ClassQ G := by
  classical
  choose n T hf using h
  let e := (Fintype.equivFin (Σ i, Fin (n i))).symm
  let U := fun a => T (e a).1 (e a).2
  apply classQ_of_treeProduct _ G U
  intro x
  let L := ⨅ a, (U a).stab (x a)
  have hl (i : ι) : Finite (L.map (q i)) := by
    apply hf i L
    intro j
    have hu (a : Σ i, Fin (n i)) : ∃ v, L ≤ (T a.1 a.2).stab v := by
      obtain ⟨b, rfl⟩ := e.surjective a
      exact ⟨x b, iInf_le _ b⟩
    exact hu ⟨i, j⟩
  let p : L →* ((i : ι) → L.map (q i)) :=
    { toFun := fun g i => (q i).subgroupMap L g
      map_one' := funext fun i => map_one ((q i).subgroupMap L)
      map_mul' := fun g h => funext fun i => map_mul ((q i).subgroupMap L) g h }
  apply (isTorsionFree_subgroup L ht).locallyIndicable_of_finite_image p
  intro g hg
  have ha := hc g.val fun i =>
    congrArg Subtype.val (congrFun (show p g = 1 from hg) i)
  exact Subgroup.mem_center_iff.mpr fun y =>
    Subtype.ext (Subgroup.mem_center_iff.mp ha y.val)

theorem classQ_of_finite_stabilizers_of_fg
    (h : ∀ i, ∀ L : Subgroup (B i), L.FG → HasFiniteStabilizerImages (MonoidHom.id L)) :
    ClassQ G := by
  apply classQ_of_finitely_generated
  intro L hl
  refine classQ_of_finite_stabilizer_images (fun i => (q i).comp L.subtype)
    (isTorsionFree_subgroup L ht) ?_ ?_
  · intro g hg
    exact Subgroup.mem_center_iff.mpr fun y =>
      Subtype.ext (Subgroup.mem_center_iff.mp (hc g.val hg) y.val)
  intro i
  apply hasFiniteStabilizerImages_of_range
  have : Group.FG L := (Group.fg_iff_subgroup_fg L).mpr hl
  apply h i
  exact (Group.fg_iff_subgroup_fg _).mp
    (Group.fg_of_surjective ((q i).comp L.subtype).rangeRestrict_surjective)

end Family

end B0194
