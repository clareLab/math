module

public import B0192.Topology.NonseparatingCover
public import B0192.Topology.Theorems
public import B0192.Descent.FreeProduct
public import B0192.LocallyIndicable.LocallyCyclic

public section

namespace B0192

open MulAction FundamentalInclusion Set

universe u

variable {G A K : Type u} [Group G] [Group A] [DivisionRing K]

theorem IsHNN.hasLinnellDivisionRings {l : A →* G} {t : G} {R : A → A → Prop}
    (h : IsHNN l t R) (hi : Function.Injective l) (hg : IsLocallyIndicable G)
    (ha : HasLinnellDivisionRings K A) : HasLinnellDivisionRings K G := by
  intro X
  let T := h.treeAction
  have hex (v : T.V) : ∃ j : DivRep (X.sub (stabilizer G v)), X.IsHughesFree _ j := by
    obtain ⟨e⟩ := h.stabilizer_equiv hi v
    obtain ⟨j, hj, _⟩ := ha.of_equiv e (X.restrict _)
    have hv := isLocallyIndicable_of_injective _ (stabilizer G v).subtype_injective hg
    exact ⟨_, X.isHughesFree_of_isLinnell hv (X.isLinnell_of_restrict _ hj)⟩
  choose i he using hex
  obtain ⟨⟨D, hd⟩, hu⟩ := graphCombination G K T X i hg he
  exact X.hasUniqueLinnell_of_isHughesFree (hu D hd)

theorem IsHNN.locallyIndicable_of_cyclic_image {l : A →* G} {t : G} {R : A → A → Prop}
    (h : IsHNN l t R) (hi : Function.Injective l) (ha : IsLocallyIndicable A)
    (B : Subgroup G) [IsCyclic B] (hb : ∀ a c, R a c → l c ∈ B) :
    IsLocallyIndicable G := by
  let C := B.map (MulAut.conj t).toMonoidHom
  let e := B.equivMapOfInjective (MulAut.conj t).toMonoidHom (MulAut.conj t).injective
  let _ : IsCyclic C := isCyclic_of_surjective e e.surjective
  refine locallyCyclicCombination G h.treeAction ?_ (h.locallyCyclic C ?_)
  · intro v
    obtain ⟨a⟩ := h.stabilizer_equiv hi v
    exact isLocallyIndicable_of_injective a.symm.toMonoidHom a.symm.injective ha
  intro a c hR
  refine ⟨l c, hb a c hR, ?_⟩
  change t * l c * t⁻¹ = l a
  rw [← h.eq a c hR, mul_inv_cancel_right]

variable {X : Type u} [TopologicalSpace X] {o b : X} {U V : Set X}

theorem FundamentalInclusion.range_le_of_surjective (ho : o ∈ U ∩ V)
    (hv : Function.Surjective (inclusion ho inter_subset_right)) :
    (ambient ho.2).range ≤ (ambient ho.1).range := by
  rintro _ ⟨x, rfl⟩
  obtain ⟨y, rfl⟩ := hv x
  exact ⟨inclusion ho inter_subset_left y, (ambient_inclusion ho inter_subset_left y).trans
    (ambient_inclusion ho inter_subset_right y).symm⟩

theorem NoncompactCoverCharacters.of_nonseparating_surface [T2Space X]
    [SecondCountableTopology X] [ConnectedSpace X] (hm : IsThreeManifold X)
    (hd : NoncompactCoverCharacters X) (ho : o ∈ U ∩ V) (hb : b ∈ U ∩ V)
    (hn : ¬ JoinedIn (U ∩ V) b o)
    (hc : ∀ a ∈ U ∩ V, JoinedIn (U ∩ V) o a ∨ JoinedIn (U ∩ V) b a)
    (huv : U ∪ V = univ) (hu : IsOpen U) (hv : IsOpen V)
    (pu : IsPathConnected U) (pv : IsPathConnected V)
    (ha : (ambient ho.2).range ≤ (ambient ho.1).range)
    (hl : HasLinnellDivisionRings K (ambient ho.1).range) :
    IsLocallyIndicable (FundamentalGroup X o) ∧
      HasLinnellDivisionRings K (FundamentalGroup X o) := by
  obtain ⟨t, h⟩ := hnn_of_open_cover hm ho hb hn hc huv hu hv pu pv ha
  obtain ⟨χ, _, _, hs⟩ := h.exists_character
  have hg := (locallyIndicable_iff_noncompactCoverCharacters hm o χ hs).mpr hd
  exact ⟨hg, h.hasLinnellDivisionRings (ambient ho.1).range.subtype_injective hg hl⟩

theorem hughesFree_of_cyclic_overlap (hm : IsThreeManifold X)
    (ho : o ∈ U ∩ V) (hb : b ∈ U ∩ V) (hn : ¬ JoinedIn (U ∩ V) b o)
    (hc : ∀ a ∈ U ∩ V, JoinedIn (U ∩ V) o a ∨ JoinedIn (U ∩ V) b a)
    (huv : U ∪ V = univ) (hu : IsOpen U) (hv : IsOpen V)
    (pu : IsPathConnected U) (pv : IsPathConnected V)
    (ha : (ambient ho.2).range ≤ (ambient ho.1).range) [IsCyclic (ambient ho.2).range]
    (hl : IsHughesFreeEmbeddable (ambient ho.1).range) :
    IsHughesFreeEmbeddable (FundamentalGroup X o) := by
  obtain ⟨t, h⟩ := hnn_of_open_cover hm ho hb hn hc huv hu hv pu pv ha
  have hi := (ambient ho.1).range.subtype_injective
  have hg := h.locallyIndicable_of_cyclic_image hi hl.1 (ambient ho.2).range
    (fun _ _ hR => hR.2)
  refine (groupCombination _ h.treeAction ?_).mpr hg
  intro v
  obtain ⟨e⟩ := h.stabilizer_equiv hi v
  exact isHughesFreeEmbeddable_of_mulEquiv e hl


end B0192
