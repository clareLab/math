module

public import B0192.Topology.CompactHomotopy
public import B0192.CrossedProduct.FiniteRelations

public section

namespace B0192.FundamentalInclusion

open Set

universe u v

variable {X : Type u} [TopologicalSpace X] {o : X} {A : Set X} (ha : o ∈ A)
    (hc : IsCompact A) (hs : Function.Surjective (ambient ha))

include hc in
theorem exists_compact_relations (F : Finset (FundamentalGroup A ⟨o, ha⟩))
    (hf : (F : Set (FundamentalGroup A ⟨o, ha⟩)) ⊆ (ambient ha).ker) :
    ∃ B : Set X, A ⊆ B ∧ IsCompact B ∧
      ∀ (C : Set X) (h : A ⊆ C), B ⊆ C → ∀ g ∈ F, inclusion ha h g = 1 := by
  choose L hl he using fun g : F => exists_compact_nullhomotopy ha g.val
    (MonoidHom.mem_ker.mp (hf g.2))
  refine ⟨A ∪ ⋃ g : F, L g, subset_union_left, hc.union (isCompact_iUnion hl), ?_⟩
  intro C h hB g hg
  exact he ⟨g, hg⟩ C h ((subset_iUnion L ⟨g, hg⟩).trans (subset_union_right.trans hB))

include hc hs in
theorem isHughesFreeEmbeddable_of_compact
    (h : ∀ B : Set X, A ⊆ B → IsCompact B →
      ∃ (C : Set X) (ho : o ∈ C), B ⊆ C ∧ IsCompact C ∧
        IsHughesFreeEmbeddable (FundamentalGroup C ⟨o, ho⟩)) :
    IsHughesFreeEmbeddable (FundamentalGroup X o) := by
  apply isHughesFreeEmbeddable_of_finite_relations (ambient ha) hs
  intro F hf
  obtain ⟨B, hb, hB, he⟩ := exists_compact_relations ha hc F hf
  obtain ⟨C, ho, hk, _, hh⟩ := h B hb hB
  let k := hb.trans hk
  exact ⟨_, inferInstance, inclusion ha k, ambient ho, ambient_inclusion ha k,
    he C k hk, hh⟩

include hc hs in
theorem exists_linnell_of_compact {K : Type u} [DivisionRing K]
    (h : ∀ B : Set X, A ⊆ B → IsCompact B →
      ∃ (C : Set X) (ho : o ∈ C), B ⊆ C ∧ IsCompact C ∧
        ∀ Z : CrossedProduct K (FundamentalGroup C ⟨o, ho⟩),
          ∃ W : DivRep (Z.sub ⊤), Z.IsLinnell ⊤ W)
    (Y : CrossedProduct K (FundamentalGroup X o)) :
    ∃ U : DivRep (Y.sub ⊤), Y.IsLinnell ⊤ U := by
  apply exists_linnell_of_finite_relations (ambient ha) hs Y
  intro F hf
  obtain ⟨B, hb, hB, he⟩ := exists_compact_relations ha hc F hf
  obtain ⟨C, ho, hk, _, hh⟩ := h B hb hB
  let k := hb.trans hk
  exact ⟨_, inferInstance, inclusion ha k, ambient ho, ambient_inclusion ha k,
    he C k hk, hh⟩

include hc hs in
theorem exists_locallyIndicable_kernel_of_compact (Q : Type v) [Group Q] [Finite Q]
    (h : ∀ B : Set X, A ⊆ B → IsCompact B →
      ∃ (C : Set X) (ho : o ∈ C), B ⊆ C ∧ IsCompact C ∧
        ∃ d : FundamentalGroup C ⟨o, ho⟩ →* Q, IsLocallyIndicable d.ker) :
    ∃ d : FundamentalGroup X o →* Q, IsLocallyIndicable d.ker := by
  apply exists_locallyIndicable_kernel_of_finite_relations (ambient ha) hs
  intro F hf
  obtain ⟨B, hb, hB, he⟩ := exists_compact_relations ha hc F hf
  obtain ⟨C, ho, hk, _, d, hh⟩ := h B hb hB
  let k := hb.trans hk
  exact ⟨_, inferInstance, inclusion ha k, ambient ho, d, ambient_inclusion ha k,
    he C k hk, hh⟩

end B0192.FundamentalInclusion
