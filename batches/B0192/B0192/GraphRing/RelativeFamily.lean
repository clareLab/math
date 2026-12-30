module

public import B0192.GraphRing.RelativeCombination
public import B0192.GraphRing.IntegralCharacter

@[expose] public section

namespace B0192

universe u

variable {G A B H : Type u} [Group G] [Group A] [Group B] [Group H]

def IsRelativelyHughesFreeEmbeddable (C : Set (Subgroup G)) : Prop :=
  ∀ (H K : Type u) [Group H] [DivisionRing K] (p : H →* G) (X : CrossedProduct K H),
    IsLocallyIndicable H → (∀ L ∈ C, X.HasHughesFree (L.comap p)) → X.HasHughesFree ⊤

def subgroupPreimages (i : A →* G) (C : Set (Subgroup G)) : Set (Subgroup A) :=
  {M | ∃ L ∈ C, M ≤ L.comap i}

theorem IsRelativelyHughesFreeEmbeddable.comap {C : Set (Subgroup G)}
    (h : IsRelativelyHughesFreeEmbeddable C) (i : A →* G) :
    IsRelativelyHughesFreeEmbeddable (subgroupPreimages i C) := by
  intro H K _ _ p X hh hx
  apply h H K (i.comp p) X hh
  intro L hl
  have he : L.comap (i.comp p) = (L.comap i).comap p := rfl
  rw [he]
  exact hx (L.comap i) ⟨L, hl, le_rfl⟩

theorem IsRelativelyHughesFreeEmbeddable.restrict {C : Set (Subgroup G)}
    (p : H →* G) {K : Type u} [DivisionRing K] (X : CrossedProduct K H)
    (hh : IsLocallyIndicable H) (hx : ∀ L ∈ C, X.HasHughesFree (L.comap p))
    (N : Subgroup H) (i : A →* G) (f : N →* A) (he : ∀ n : N, i (f n) = p n)
    (h : IsRelativelyHughesFreeEmbeddable (subgroupPreimages i C)) :
    X.HasHughesFree N := by
  apply X.hasHughesFree_of_restrict N
  apply h N K f (X.restrict N) (isLocallyIndicable_of_injective N.subtype N.subtype_injective hh)
  rintro M ⟨L, hl, hm⟩
  have hle : (M.comap f).map N.subtype ≤ L.comap p := by
    rintro _ ⟨n, hn, rfl⟩
    change p n ∈ L
    rw [← he]
    exact hm hn
  obtain ⟨j, hj⟩ := X.hasHughesFree_of_le hle (hx L hl)
  exact ⟨_, X.isHughesFree_restrictSub N (M.comap f) hj⟩

theorem relative_iff_character_kernel (C : Set (Subgroup G)) (χ : G →* Multiplicative ℤ) :
    IsRelativelyHughesFreeEmbeddable C ↔
      IsRelativelyHughesFreeEmbeddable (subgroupPreimages χ.ker.subtype C) := by
  refine ⟨fun h => h.comap _, ?_⟩
  intro h H K _ _ p X hh hx
  let N := (χ.comp p).ker
  let f := (p.comp N.subtype).codRestrict χ.ker (fun n => n.2)
  exact hasHughesFree_of_character (χ.comp p) X
    (h.restrict p X hh hx N χ.ker.subtype f (fun _ => rfl))

theorem relative_iff_tree (C : Set (Subgroup G)) (T : TreeAction G) :
    IsRelativelyHughesFreeEmbeddable C ↔
      ∀ v : T.V, IsRelativelyHughesFreeEmbeddable
        (subgroupPreimages (MulAction.stabilizer G v).subtype C) := by
  refine ⟨fun h _ => h.comap _, ?_⟩
  intro h H K _ _ p X hh hx
  apply X.hasHughesFree_of_tree p T hh
  intro v
  let L := MulAction.stabilizer G v
  let N := L.comap p
  let f := (p.comp N.subtype).codRestrict L (fun n => n.2)
  exact (h v).restrict p X hh hx N L.subtype f (fun _ => rfl)

def conjugateSubgroups (l : A →* G) (r : B →* G) : Set (Subgroup G) :=
  {M | ∃ g : G, M ≤ (conjugateHom g l).range ∨ M ≤ (conjugateHom g r).range}

theorem relativeCombination_iff_family (l : A →* G) (r : B →* G) :
    RelativeCombination l r ↔ IsRelativelyHughesFreeEmbeddable (conjugateSubgroups l r) := by
  constructor
  · intro h H K _ _ p X hh hx
    exact h H K p X hh (fun g => hx _ ⟨g, Or.inl le_rfl⟩) (fun g => hx _ ⟨g, Or.inr le_rfl⟩)
  intro h H K _ _ p X hh hl hr
  apply h H K p X hh
  rintro M ⟨g, h | h⟩
  · exact X.hasHughesFree_of_le (Subgroup.comap_mono h) (hl g)
  exact X.hasHughesFree_of_le (Subgroup.comap_mono h) (hr g)

end B0192
