module

public import B0162.SignVector
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

@[expose] public section

namespace B0162

open Finset

variable {n : ℕ} (lab : (Fin n → SignType) → Fin n × SignType)

def labelSet (σ : Finset (Fin n → SignType)) : Finset (Fin n × SignType) := σ.image lab

def IsCoveredChain (σ : Finset (Fin n → SignType)) : Prop :=
  IsFaceChain σ ∧ σ.Nonempty ∧ chainSupport σ ⊆ labelSet lab σ

def IsUpEdge (ρ τ : Finset (Fin n → SignType)) : Prop :=
  IsFaceChain τ ∧ ρ.Nonempty ∧ ρ ⊆ τ ∧ τ.card = ρ.card + 1 ∧ chainSupport τ ⊆ labelSet lab ρ

def IsAntipodalEdge (σ τ : Finset (Fin n → SignType)) : Prop :=
  IsCoveredChain lab σ ∧ (0 : Fin n → SignType) ∉ σ ∧ σ.card = (chainSupport σ).card ∧
    τ = σ.image fun x => -x

def chainGraph : SimpleGraph (Finset (Fin n → SignType)) :=
  SimpleGraph.fromRel fun σ τ => IsUpEdge lab σ τ ∨ IsAntipodalEdge lab σ τ

open Classical in
noncomputable def upCandidates (σ : Finset (Fin n → SignType)) : Finset (Fin n → SignType) :=
  univ.filter fun z =>
    z ∉ σ ∧ IsFaceChain (insert z σ) ∧ chainSupport (insert z σ) ⊆ labelSet lab σ

open Classical in
noncomputable def downCandidates (σ : Finset (Fin n → SignType)) : Finset (Fin n → SignType) :=
  σ.filter fun x => (σ.erase x).Nonempty ∧ chainSupport σ ⊆ labelSet lab (σ.erase x)

variable {lab}

theorem IsUpEdge.covered_left {ρ τ : Finset (Fin n → SignType)} (h : IsUpEdge lab ρ τ) :
    IsCoveredChain lab ρ :=
  ⟨h.1.mono h.2.2.1, h.2.1, (chainSupport_mono h.2.2.1).trans h.2.2.2.2⟩

theorem IsUpEdge.covered_right {ρ τ : Finset (Fin n → SignType)} (h : IsUpEdge lab ρ τ) :
    IsCoveredChain lab τ :=
  ⟨h.1, Finset.Nonempty.mono h.2.2.1 h.2.1, h.2.2.2.2.trans (image_subset_image h.2.2.1)⟩

theorem labelSet_image_neg (hanti : ∀ x, x ≠ 0 → lab (-x) = negPair (lab x))
    {σ : Finset (Fin n → SignType)} (h0σ : (0 : Fin n → SignType) ∉ σ) :
    labelSet lab (σ.image fun x => -x) = (labelSet lab σ).image negPair := by
  classical
  unfold labelSet
  rw [image_image, image_image]
  refine image_congr fun x hx => ?_
  show lab (-x) = negPair (lab x)
  exact hanti x fun h => h0σ (h ▸ hx)

theorem IsAntipodalEdge.symm (hanti : ∀ x, x ≠ 0 → lab (-x) = negPair (lab x))
    {σ τ : Finset (Fin n → SignType)} (h : IsAntipodalEdge lab σ τ) :
    IsAntipodalEdge lab τ σ := by
  classical
  obtain ⟨⟨hch, hne, hcov⟩, h0, hcard, rfl⟩ := h
  have h0' : (0 : Fin n → SignType) ∉ σ.image fun x => -x := by
    intro hm
    obtain ⟨x, hx, hx0⟩ := mem_image.1 hm
    exact h0 (neg_eq_zero_iff_eq_zero.1 hx0 ▸ hx)
  refine ⟨⟨hch.image_neg, hne.image _, ?_⟩, h0', ?_, ?_⟩
  · rw [chainSupport_image_neg, labelSet_image_neg hanti h0]
    exact image_subset_image hcov
  · rw [chainSupport_image_neg, card_image_of_injective _ negPair_injective,
      card_image_of_injective _ neg_injective_signVector]
    exact hcard
  · rw [image_image]
    have e : ((fun x : Fin n → SignType => -x) ∘ fun x => -x) = id := funext neg_neg_signVector
    rw [e, image_id]

theorem IsAntipodalEdge.ne {σ τ : Finset (Fin n → SignType)} (h : IsAntipodalEdge lab σ τ) :
    σ ≠ τ := by
  classical
  obtain ⟨⟨hch, hne, -⟩, h0, -, rfl⟩ := h
  intro he
  obtain ⟨y, hy⟩ := hne
  have hy' : -y ∈ σ := by
    rw [he]
    exact mem_image_of_mem _ hy
  exact h0 (eq_zero_of_isOnFace_neg (hch y hy (-y) hy') ▸ hy)

theorem chainGraph_adj_iff (hanti : ∀ x, x ≠ 0 → lab (-x) = negPair (lab x))
    {σ τ : Finset (Fin n → SignType)} :
    (chainGraph lab).Adj σ τ ↔
      IsUpEdge lab σ τ ∨ IsUpEdge lab τ σ ∨ IsAntipodalEdge lab σ τ := by
  classical
  rw [chainGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, (h | h) | (h | h)⟩
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (h.symm hanti))
  · rintro (h | h | h)
    · refine ⟨fun he => ?_, Or.inl (Or.inl h)⟩
      have := h.2.2.2.1
      rw [he] at this
      omega
    · refine ⟨fun he => ?_, Or.inr (Or.inl h)⟩
      have := h.2.2.2.1
      rw [he] at this
      omega
    · exact ⟨h.ne, Or.inl (Or.inr h)⟩

theorem covered_of_adj (hanti : ∀ x, x ≠ 0 → lab (-x) = negPair (lab x))
    {σ τ : Finset (Fin n → SignType)} (h : (chainGraph lab).Adj σ τ) : IsCoveredChain lab σ := by
  classical
  rcases (chainGraph_adj_iff hanti).1 h with h | h | h
  · exact h.covered_left
  · exact h.covered_right
  · exact h.1

theorem card_filter_isUpEdge {σ : Finset (Fin n → SignType)} [DecidablePred (IsUpEdge lab σ)]
    (hσ : σ.Nonempty) : (univ.filter (IsUpEdge lab σ)).card = (upCandidates lab σ).card := by
  classical
  symm
  refine card_bij (fun z _ => insert z σ) ?_ ?_ ?_
  · intro z hz
    obtain ⟨hzσ, hch, hsub⟩ := (mem_filter.1 hz).2
    exact mem_filter.2 ⟨mem_univ _, hch, hσ, subset_insert z σ, card_insert_of_notMem hzσ, hsub⟩
  · intro z hz z' hz' he
    have hzσ := (mem_filter.1 hz).2.1
    have hm : z ∈ insert z' σ := by
      rw [← he]
      exact mem_insert_self z σ
    rcases mem_insert.1 hm with h | h
    · exact h
    · exact absurd h hzσ
  · intro τ hτ
    obtain ⟨hch, -, hsub, hcard, hcs⟩ := (mem_filter.1 hτ).2
    have h1 : (τ \ σ).card = 1 := by
      rw [card_sdiff_of_subset hsub]
      omega
    obtain ⟨z, hz⟩ := card_eq_one.1 h1
    have hzm : z ∈ τ \ σ := by
      rw [hz]
      exact mem_singleton_self z
    have hzσ := (mem_sdiff.1 hzm).2
    have hτeq : insert z σ = τ := by
      refine eq_of_subset_of_card_le (insert_subset (mem_sdiff.1 hzm).1 hsub) ?_
      rw [card_insert_of_notMem hzσ, hcard]
    refine ⟨z, mem_filter.2 ⟨mem_univ _, hzσ, ?_, ?_⟩, hτeq⟩
    · rw [hτeq]
      exact hch
    · rw [hτeq]
      exact hcs

theorem card_filter_isUpEdge_left {σ : Finset (Fin n → SignType)}
    [DecidablePred fun ρ => IsUpEdge lab ρ σ] (hσ : IsFaceChain σ) :
    (univ.filter fun ρ => IsUpEdge lab ρ σ).card = (downCandidates lab σ).card := by
  classical
  symm
  refine card_bij (fun x _ => σ.erase x) ?_ ?_ ?_
  · intro x hx
    obtain ⟨hxσ, hne, hsub⟩ := mem_filter.1 hx
    refine mem_filter.2 ⟨mem_univ _, hσ, hne, erase_subset x σ, ?_, hsub⟩
    rw [card_erase_of_mem hxσ]
    have := card_pos.2 ⟨x, hxσ⟩
    omega
  · intro x hx x' hx' he
    have hx'σ := (mem_filter.1 hx').1
    by_contra hne
    have hm : x' ∈ σ.erase x := mem_erase.2 ⟨Ne.symm hne, hx'σ⟩
    rw [he] at hm
    exact notMem_erase x' σ hm
  · intro ρ hρ
    obtain ⟨-, hne, hsub, hcard, hcs⟩ := (mem_filter.1 hρ).2
    have h1 : (σ \ ρ).card = 1 := by
      rw [card_sdiff_of_subset hsub]
      omega
    obtain ⟨x, hx⟩ := card_eq_one.1 h1
    have hxm : x ∈ σ \ ρ := by
      rw [hx]
      exact mem_singleton_self x
    have hxσ := (mem_sdiff.1 hxm).1
    have hxρ := (mem_sdiff.1 hxm).2
    have hρeq : σ.erase x = ρ := by
      symm
      refine eq_of_subset_of_card_le (fun w hw => mem_erase.2 ⟨fun h => hxρ (h ▸ hw), hsub hw⟩) ?_
      rw [card_erase_of_mem hxσ]
      omega
    refine ⟨x, mem_filter.2 ⟨hxσ, ?_, ?_⟩, hρeq⟩
    · rw [hρeq]
      exact hne
    · rw [hρeq]
      exact hcs

theorem card_filter_isAntipodalEdge_of {σ : Finset (Fin n → SignType)}
    [DecidablePred (IsAntipodalEdge lab σ)] (hσ : IsCoveredChain lab σ)
    (h0 : (0 : Fin n → SignType) ∉ σ) (hc : σ.card = (chainSupport σ).card) :
    (univ.filter (IsAntipodalEdge lab σ)).card = 1 :=
  card_eq_one.2 ⟨σ.image fun x => -x, eq_singleton_iff_unique_mem.2
    ⟨mem_filter.2 ⟨mem_univ _, hσ, h0, hc, rfl⟩, fun _ hτ => (mem_filter.1 hτ).2.2.2.2⟩⟩

theorem card_filter_isAntipodalEdge_of_not {σ : Finset (Fin n → SignType)}
    [DecidablePred (IsAntipodalEdge lab σ)]
    (h : ¬ ((0 : Fin n → SignType) ∉ σ ∧ σ.card = (chainSupport σ).card)) :
    (univ.filter (IsAntipodalEdge lab σ)).card = 0 := by
  classical
  refine card_eq_zero.2 (eq_empty_of_forall_notMem fun τ hτ => h ?_)
  obtain ⟨-, h1, h2, -⟩ := (mem_filter.1 hτ).2
  exact ⟨h1, h2⟩

open Classical in
theorem degree_eq (hanti : ∀ x, x ≠ 0 → lab (-x) = negPair (lab x))
    [DecidableRel (chainGraph lab).Adj] {σ : Finset (Fin n → SignType)}
    (hσ : IsCoveredChain lab σ) :
    (chainGraph lab).degree σ = (upCandidates lab σ).card + (downCandidates lab σ).card +
      (univ.filter (IsAntipodalEdge lab σ)).card := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  have e : (univ.filter fun τ => (chainGraph lab).Adj σ τ) =
      univ.filter (IsUpEdge lab σ) ∪ ((univ.filter fun ρ => IsUpEdge lab ρ σ) ∪
        univ.filter (IsAntipodalEdge lab σ)) := by
    ext τ
    simp only [mem_filter, mem_univ, true_and, mem_union]
    exact chainGraph_adj_iff hanti
  have d1 : Disjoint (univ.filter fun ρ => IsUpEdge lab ρ σ)
      (univ.filter (IsAntipodalEdge lab σ)) := by
    refine disjoint_left.2 fun τ h1 h2 => ?_
    obtain ⟨-, -, -, hc1, -⟩ := (mem_filter.1 h1).2
    obtain ⟨-, -, -, rfl⟩ := (mem_filter.1 h2).2
    rw [card_image_of_injective _ neg_injective_signVector] at hc1
    omega
  have d2 : Disjoint (univ.filter (IsUpEdge lab σ)) ((univ.filter fun ρ => IsUpEdge lab ρ σ) ∪
      univ.filter (IsAntipodalEdge lab σ)) := by
    refine disjoint_left.2 fun τ h1 h2 => ?_
    obtain ⟨-, -, -, hc1, -⟩ := (mem_filter.1 h1).2
    rcases mem_union.1 h2 with h2 | h2
    · obtain ⟨-, -, -, hc2, -⟩ := (mem_filter.1 h2).2
      omega
    · obtain ⟨-, -, -, rfl⟩ := (mem_filter.1 h2).2
      rw [card_image_of_injective _ neg_injective_signVector] at hc1
      omega
  rw [e, card_union_of_disjoint d2, card_union_of_disjoint d1, card_filter_isUpEdge hσ.2.1,
    card_filter_isUpEdge_left hσ.1, add_assoc]

theorem negPair_notMem_labelSet (h0 : ∀ x, (lab x).2 ≠ 0)
    (hcomp : ∀ x y, IsOnFace x y → x ≠ y → lab x ≠ negPair (lab y))
    {σ : Finset (Fin n → SignType)} (hσ : IsFaceChain σ) {p : Fin n × SignType}
    (hp : p ∈ labelSet lab σ) : negPair p ∉ labelSet lab σ := by
  classical
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hp
  intro hq
  obtain ⟨y, hy, hyx⟩ := mem_image.1 hq
  by_cases hxy : x = y
  · subst hxy
    have e := congrArg Prod.snd hyx
    exact signType_ne_neg_self (h0 x) e
  · rcases hσ x hx y hy with h | h
    · exact hcomp x y h hxy (by rw [hyx, negPair_negPair])
    · exact hcomp y x h (Ne.symm hxy) hyx

theorem labelSet_erase_of_injOn {σ : Finset (Fin n → SignType)} {x : Fin n → SignType}
    (hinj : Set.InjOn lab σ) (hx : x ∈ σ) :
    labelSet lab (σ.erase x) = (labelSet lab σ).erase (lab x) := by
  classical
  ext q
  simp only [labelSet, mem_image, mem_erase]
  constructor
  · rintro ⟨w, ⟨hwx, hw⟩, rfl⟩
    exact ⟨fun he => hwx (hinj hw hx he), w, hw, rfl⟩
  · rintro ⟨hq, w, hw, rfl⟩
    exact ⟨w, ⟨fun he => hq (by rw [he]), hw⟩, rfl⟩

theorem labelSet_erase_eq {σ : Finset (Fin n → SignType)} {x x' : Fin n → SignType}
    (_hx : x ∈ σ) (hx' : x' ∈ σ) (hne : x ≠ x') (he : lab x = lab x') :
    labelSet lab (σ.erase x) = labelSet lab σ := by
  classical
  refine Subset.antisymm (image_subset_image (erase_subset x σ)) fun q hq => ?_
  obtain ⟨w, hw, rfl⟩ := mem_image.1 hq
  by_cases hwx : w = x
  · rw [hwx, he]
    exact mem_image_of_mem lab (mem_erase.2 ⟨Ne.symm hne, hx'⟩)
  · exact mem_image_of_mem lab (mem_erase.2 ⟨hwx, hw⟩)

theorem IsCoveredChain.card_bounds {σ : Finset (Fin n → SignType)} (hσ : IsCoveredChain lab σ)
    {y : Fin n → SignType} (hy : y ∈ σ) (htop : ∀ x ∈ σ, IsOnFace x y) :
    (signedSupport y).card ≤ (labelSet lab σ).card ∧ (labelSet lab σ).card ≤ σ.card ∧
      σ.card ≤ (signedSupport y).card + 1 := by
  classical
  refine ⟨?_, card_image_le, hσ.1.card_le htop⟩
  rw [← chainSupport_eq_of_top hy htop]
  exact card_le_card hσ.2.2

theorem card_ne_of_notMem {σ : Finset (Fin n → SignType)} {z : Fin n → SignType} (hz : z ∉ σ)
    (hch : IsFaceChain (insert z σ)) {x : Fin n → SignType} (hx : x ∈ σ) :
    (signedSupport x).card ≠ (signedSupport z).card := fun he =>
  hz (hch.eq_of_card_eq (mem_insert_of_mem hx) (mem_insert_self z σ) he ▸ hx)

theorem upCandidates_full {σ : Finset (Fin n → SignType)} {y z : Fin n → SignType}
    (hσ : IsCoveredChain lab σ) (htop : ∀ x ∈ σ, IsOnFace x y)
    (hcard : σ.card = (signedSupport y).card + 1) (hz : z ∈ upCandidates lab σ) :
    signedSupport z = labelSet lab σ ∧ (labelSet lab σ).card = (signedSupport y).card + 1 := by
  classical
  obtain ⟨hzσ, hch, hsub⟩ := (mem_filter.1 hz).2
  have hrange : (σ.image fun x => (signedSupport x).card) = range ((signedSupport y).card + 1) :=
    eq_of_subset_of_card_le (sizes_subset_range htop) (by rw [card_range, hσ.1.card_sizes, hcard])
  have hk : (signedSupport y).card + 1 ≤ (signedSupport z).card := by
    by_contra hlt
    have hm : (signedSupport z).card ∈ σ.image fun x => (signedSupport x).card := by
      rw [hrange]
      exact mem_range.2 (by omega)
    obtain ⟨x, hx, he⟩ := mem_image.1 hm
    exact card_ne_of_notMem hzσ hch hx he
  have hzl : signedSupport z ⊆ labelSet lab σ := by
    rw [chainSupport_insert] at hsub
    exact subset_union_left.trans hsub
  have hl := card_le_card hzl
  have hl2 : (labelSet lab σ).card ≤ σ.card := card_image_le
  exact ⟨eq_of_subset_of_card_le hzl (by omega), by omega⟩

theorem card_upCandidates_full_succ (h0 : ∀ x, (lab x).2 ≠ 0)
    (hcomp : ∀ x y, IsOnFace x y → x ≠ y → lab x ≠ negPair (lab y))
    {σ : Finset (Fin n → SignType)} {y : Fin n → SignType} (hσ : IsCoveredChain lab σ)
    (hy : y ∈ σ) (htop : ∀ x ∈ σ, IsOnFace x y) (hcard : σ.card = (signedSupport y).card + 1)
    (hl : (labelSet lab σ).card = (signedSupport y).card + 1) :
    (upCandidates lab σ).card = 1 := by
  classical
  have hS : signedSupport (ofSignedSet (labelSet lab σ)) = labelSet lab σ := by
    refine signedSupport_ofSignedSet (fun p hp => ?_)
      fun p hp => negPair_notMem_labelSet h0 hcomp hσ.1 hp
    obtain ⟨x, -, rfl⟩ := mem_image.1 hp
    exact h0 x
  have hcs := chainSupport_eq_of_top hy htop
  have hyl : signedSupport y ⊆ labelSet lab σ := by
    rw [← hcs]
    exact hσ.2.2
  have hyz : ∀ x ∈ σ, IsOnFace x (ofSignedSet (labelSet lab σ)) := fun x hx =>
    isOnFace_iff_subset.2 ((isOnFace_iff_subset.1 (htop x hx)).trans (hyl.trans hS.symm.subset))
  refine card_eq_one.2 ⟨ofSignedSet (labelSet lab σ), eq_singleton_iff_unique_mem.2 ⟨?_, ?_⟩⟩
  · refine mem_filter.2 ⟨mem_univ _, fun hm => ?_, hσ.1.insert fun x hx => Or.inl (hyz x hx), ?_⟩
    · have := card_le_of_isOnFace (htop _ hm)
      rw [hS] at this
      omega
    · rw [chainSupport_insert, hS]
      exact union_subset (Subset.refl _) hσ.2.2
  · intro z hz
    exact signedSupport_injective ((upCandidates_full hσ htop hcard hz).1.trans hS.symm)

theorem card_upCandidates_full_eq {σ : Finset (Fin n → SignType)} {y : Fin n → SignType}
    (hσ : IsCoveredChain lab σ) (htop : ∀ x ∈ σ, IsOnFace x y)
    (hcard : σ.card = (signedSupport y).card + 1)
    (hl : (labelSet lab σ).card = (signedSupport y).card) :
    (upCandidates lab σ).card = 0 := by
  classical
  refine card_eq_zero.2 (eq_empty_of_forall_notMem fun z hz => ?_)
  have := (upCandidates_full hσ htop hcard hz).2
  omega

theorem card_downCandidates_full_succ {σ : Finset (Fin n → SignType)} {y : Fin n → SignType}
    (hσ : IsCoveredChain lab σ) (hy : y ∈ σ) (htop : ∀ x ∈ σ, IsOnFace x y)
    (hcard : σ.card = (signedSupport y).card + 1)
    (hl : (labelSet lab σ).card = (signedSupport y).card + 1) (hk : 1 ≤ (signedSupport y).card) :
    (downCandidates lab σ).card = 1 := by
  classical
  have hcs := chainSupport_eq_of_top hy htop
  have hinj : Set.InjOn lab σ := card_image_iff.1 (hl.trans hcard.symm)
  have hW : (σ.filter fun x => lab x ∉ chainSupport σ).card = 1 := by
    have e : (σ.filter fun x => lab x ∉ chainSupport σ).card =
        (labelSet lab σ \ chainSupport σ).card := by
      refine card_bij (fun x _ => lab x) ?_ ?_ ?_
      · intro x hx
        obtain ⟨hxσ, hxc⟩ := mem_filter.1 hx
        exact mem_sdiff.2 ⟨mem_image_of_mem lab hxσ, hxc⟩
      · intro x hx x' hx' he
        exact hinj (mem_filter.1 hx).1 (mem_filter.1 hx').1 he
      · intro q hq
        obtain ⟨hq1, hq2⟩ := mem_sdiff.1 hq
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hq1
        exact ⟨x, mem_filter.2 ⟨hx, hq2⟩, rfl⟩
    rw [e, card_sdiff_of_subset hσ.2.2, hl, hcs]
    omega
  have he : downCandidates lab σ = σ.filter fun x => lab x ∉ chainSupport σ := by
    ext x
    simp only [downCandidates, mem_filter]
    constructor
    · rintro ⟨hx, -, hsub⟩
      refine ⟨hx, fun hc => ?_⟩
      have := hsub hc
      rw [labelSet_erase_of_injOn hinj hx] at this
      exact notMem_erase _ _ this
    · rintro ⟨hx, hc⟩
      refine ⟨hx, ?_, ?_⟩
      · rw [← card_pos, card_erase_of_mem hx]
        omega
      · rw [labelSet_erase_of_injOn hinj hx]
        intro q hq
        exact mem_erase.2 ⟨fun h => hc (h ▸ hq), hσ.2.2 hq⟩
  rw [he, hW]

theorem card_downCandidates_full_eq {σ : Finset (Fin n → SignType)} {y : Fin n → SignType}
    (hσ : IsCoveredChain lab σ) (hy : y ∈ σ) (htop : ∀ x ∈ σ, IsOnFace x y)
    (hcard : σ.card = (signedSupport y).card + 1)
    (hl : (labelSet lab σ).card = (signedSupport y).card) :
    (downCandidates lab σ).card = 2 := by
  classical
  have hcs := chainSupport_eq_of_top hy htop
  have hLeq : labelSet lab σ = chainSupport σ :=
    (eq_of_subset_of_card_le hσ.2.2 (by rw [hl, hcs])).symm
  have hninj : ¬ Set.InjOn lab σ := fun hinj => by
    have := card_image_iff.2 hinj
    change (labelSet lab σ).card = σ.card at this
    omega
  obtain ⟨u, hu, u', hu', he, hne⟩ : ∃ u ∈ σ, ∃ u' ∈ σ, lab u = lab u' ∧ u ≠ u' := by
    by_contra hc
    push Not at hc
    exact hninj fun a ha b hb hab => hc a ha b hb hab
  have hEu := labelSet_erase_eq hu hu' hne he
  have hEu' := labelSet_erase_eq hu' hu (Ne.symm hne) he.symm
  have h1 : (labelSet lab (σ.erase u)).card = (σ.erase u).card := by
    rw [hEu, card_erase_of_mem hu]
    omega
  have hinj : Set.InjOn lab (σ.erase u) := card_image_iff.1 h1
  have hD : downCandidates lab σ = {u, u'} := by
    ext x
    simp only [downCandidates, mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hx, -, hsub⟩
      by_contra hxu
      push Not at hxu
      obtain ⟨hxu1, hxu2⟩ := hxu
      have hlx : lab x ∈ chainSupport σ := by
        rw [← hLeq]
        exact mem_image_of_mem lab hx
      obtain ⟨w, hw, hwe⟩ := mem_image.1 (hsub hlx)
      obtain ⟨hwx, hwσ⟩ := mem_erase.1 hw
      by_cases hwu : w = u
      · rw [hwu] at hwe
        exact hxu2 (hinj (mem_erase.2 ⟨hxu1, hx⟩) (mem_erase.2 ⟨Ne.symm hne, hu'⟩)
          (hwe.symm.trans he))
      · exact hwx (hinj (mem_erase.2 ⟨hwu, hwσ⟩) (mem_erase.2 ⟨hxu1, hx⟩) hwe)
    · rintro (hx | hx)
      · rw [hx]
        refine ⟨hu, ⟨u', mem_erase.2 ⟨Ne.symm hne, hu'⟩⟩, ?_⟩
        rw [hEu]
        exact hσ.2.2
      · rw [hx]
        refine ⟨hu', ⟨u, mem_erase.2 ⟨hne, hu⟩⟩, ?_⟩
        rw [hEu']
        exact hσ.2.2
  rw [hD, card_pair_eq_two_iff.2 hne]

theorem labelSet_eq_of_card_eq {σ : Finset (Fin n → SignType)} {y : Fin n → SignType}
    (hσ : IsCoveredChain lab σ) (hy : y ∈ σ) (htop : ∀ x ∈ σ, IsOnFace x y)
    (hcard : σ.card = (signedSupport y).card) :
    labelSet lab σ = chainSupport σ ∧ Set.InjOn lab σ := by
  classical
  have hcs := chainSupport_eq_of_top hy htop
  have h1 := card_le_card hσ.2.2
  have h2 : (labelSet lab σ).card ≤ σ.card := card_image_le
  rw [hcs] at h1
  refine ⟨(eq_of_subset_of_card_le hσ.2.2 ?_).symm, card_image_iff.1 ?_⟩
  · rw [hcs]
    omega
  · change (labelSet lab σ).card = σ.card
    omega

theorem downCandidates_eq_empty {σ : Finset (Fin n → SignType)} {y : Fin n → SignType}
    (hσ : IsCoveredChain lab σ) (hy : y ∈ σ) (htop : ∀ x ∈ σ, IsOnFace x y)
    (hcard : σ.card = (signedSupport y).card) : downCandidates lab σ = ∅ := by
  classical
  obtain ⟨hL, hinj⟩ := labelSet_eq_of_card_eq hσ hy htop hcard
  refine eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨hxσ, -, hsub⟩ := mem_filter.1 hx
  have hlx : lab x ∈ chainSupport σ := by
    rw [← hL]
    exact mem_image_of_mem lab hxσ
  have := hsub hlx
  rw [labelSet_erase_of_injOn hinj hxσ] at this
  exact notMem_erase _ _ this

theorem exists_missing_size {σ : Finset (Fin n → SignType)} {y : Fin n → SignType}
    (hch : IsFaceChain σ) (htop : ∀ x ∈ σ, IsOnFace x y)
    (hcard : σ.card = (signedSupport y).card) :
    ∃ h, range ((signedSupport y).card + 1) \ (σ.image fun x => (signedSupport x).card) = {h} := by
  classical
  refine card_eq_one.1 ?_
  rw [card_sdiff_of_subset (sizes_subset_range htop), card_range, hch.card_sizes, hcard]
  omega

theorem card_eq_of_mem_upCandidates {σ : Finset (Fin n → SignType)} {y z : Fin n → SignType}
    {h : ℕ} (hσ : IsCoveredChain lab σ) (hy : y ∈ σ) (htop : ∀ x ∈ σ, IsOnFace x y)
    (hcard : σ.card = (signedSupport y).card)
    (hh : range ((signedSupport y).card + 1) \ (σ.image fun x => (signedSupport x).card) = {h})
    (hz : z ∈ upCandidates lab σ) : (signedSupport z).card = h := by
  classical
  obtain ⟨hL, -⟩ := labelSet_eq_of_card_eq hσ hy htop hcard
  obtain ⟨hzσ, hch, hsub⟩ := (mem_filter.1 hz).2
  have hzy : signedSupport z ⊆ signedSupport y := by
    rw [chainSupport_insert, hL, chainSupport_eq_of_top hy htop] at hsub
    exact subset_union_left.trans hsub
  have hm : (signedSupport z).card ∈
      range ((signedSupport y).card + 1) \ (σ.image fun x => (signedSupport x).card) := by
    refine mem_sdiff.2 ⟨mem_range.2 (Nat.lt_succ_of_le (card_le_card hzy)), fun hm => ?_⟩
    obtain ⟨x, hx, he⟩ := mem_image.1 hm
    exact card_ne_of_notMem hzσ hch hx he
  rw [hh] at hm
  exact mem_singleton.1 hm

theorem card_upCandidates_of_zero_notMem {σ : Finset (Fin n → SignType)}
    {y : Fin n → SignType} (hσ : IsCoveredChain lab σ) (hy : y ∈ σ)
    (htop : ∀ x ∈ σ, IsOnFace x y) (hcard : σ.card = (signedSupport y).card)
    (h0σ : (0 : Fin n → SignType) ∉ σ) : (upCandidates lab σ).card = 1 := by
  classical
  obtain ⟨h, hh⟩ := exists_missing_size hσ.1 htop hcard
  have hh0 : h = 0 := by
    have hm : 0 ∈ range ((signedSupport y).card + 1) \
        (σ.image fun x => (signedSupport x).card) := by
      refine mem_sdiff.2 ⟨mem_range.2 (Nat.succ_pos _), fun hm => ?_⟩
      obtain ⟨x, hx, he⟩ := mem_image.1 hm
      exact h0σ (eq_zero_of_signedSupport_eq_empty (card_eq_zero.1 he) ▸ hx)
    rw [hh] at hm
    exact (mem_singleton.1 hm).symm
  refine card_eq_one.2 ⟨0, eq_singleton_iff_unique_mem.2 ⟨?_, fun z hz => ?_⟩⟩
  · refine mem_filter.2 ⟨mem_univ _, h0σ, hσ.1.insert fun x _ => Or.inr (zero_isOnFace x), ?_⟩
    rw [chainSupport_insert, signedSupport_zero, empty_union]
    exact hσ.2.2
  · have := card_eq_of_mem_upCandidates hσ hy htop hcard hh hz
    rw [hh0] at this
    exact eq_zero_of_signedSupport_eq_empty (card_eq_zero.1 this)

theorem card_upCandidates_of_zero_mem {σ : Finset (Fin n → SignType)}
    {y : Fin n → SignType} (hσ : IsCoveredChain lab σ) (hy : y ∈ σ)
    (htop : ∀ x ∈ σ, IsOnFace x y) (hcard : σ.card = (signedSupport y).card)
    (h0σ : (0 : Fin n → SignType) ∈ σ) : (upCandidates lab σ).card = 2 := by
  classical
  obtain ⟨hL, -⟩ := labelSet_eq_of_card_eq hσ hy htop hcard
  have hcs := chainSupport_eq_of_top hy htop
  obtain ⟨h, hh⟩ := exists_missing_size hσ.1 htop hcard
  have hhm : h ∈ range ((signedSupport y).card + 1) \
      (σ.image fun x => (signedSupport x).card) := by
    rw [hh]
    exact mem_singleton_self h
  have hmem : ∀ i, i ≤ (signedSupport y).card → i ≠ h → ∃ x ∈ σ, (signedSupport x).card = i := by
    intro i hi hne
    by_contra hc
    have hm : i ∈ range ((signedSupport y).card + 1) \
        (σ.image fun x => (signedSupport x).card) := by
      refine mem_sdiff.2 ⟨mem_range.2 (by omega), fun hm => ?_⟩
      obtain ⟨x, hx, he⟩ := mem_image.1 hm
      exact hc ⟨x, hx, he⟩
    rw [hh] at hm
    exact hne (mem_singleton.1 hm)
  have hnot : ∀ x ∈ σ, (signedSupport x).card ≠ h := fun x hx he =>
    (mem_sdiff.1 hhm).2 (mem_image.2 ⟨x, hx, he⟩)
  have hh0 : h ≠ 0 := fun he => hnot 0 h0σ (by rw [signedSupport_zero, card_empty, he])
  have hhk : h ≠ (signedSupport y).card := fun he => hnot y hy he.symm
  have hhle : h ≤ (signedSupport y).card := by
    have := mem_range.1 (mem_sdiff.1 hhm).1
    omega
  obtain ⟨x₁, hx₁, hc₁⟩ := hmem (h - 1) (by omega) (by omega)
  obtain ⟨x₂, hx₂, hc₂⟩ := hmem (h + 1) (by omega) (by omega)
  have h12 : IsOnFace x₁ x₂ := hσ.1.isOnFace_of_card_le hx₁ hx₂ (by omega)
  have hchar : ∀ z, z ∈ upCandidates lab σ ↔
      IsOnFace x₁ z ∧ IsOnFace z x₂ ∧ (signedSupport z).card = h := by
    intro z
    constructor
    · intro hz
      have hzc := card_eq_of_mem_upCandidates hσ hy htop hcard hh hz
      obtain ⟨-, hch, -⟩ := (mem_filter.1 hz).2
      refine ⟨?_, ?_, hzc⟩
      · rcases hch x₁ (mem_insert_of_mem hx₁) z (mem_insert_self z σ) with h' | h'
        · exact h'
        · have := card_le_of_isOnFace h'
          omega
      · rcases hch z (mem_insert_self z σ) x₂ (mem_insert_of_mem hx₂) with h' | h'
        · exact h'
        · have := card_le_of_isOnFace h'
          omega
    · rintro ⟨h1, h2, hzc⟩
      refine mem_filter.2 ⟨mem_univ _, fun hz => hnot z hz hzc, hσ.1.insert fun w hw => ?_, ?_⟩
      · by_cases hw' : (signedSupport w).card ≤ h - 1
        · exact Or.inl (isOnFace_trans (hσ.1.isOnFace_of_card_le hw hx₁ (by omega)) h1)
        · have hwh : (signedSupport w).card ≠ h := hnot w hw
          exact Or.inr (isOnFace_trans h2 (hσ.1.isOnFace_of_card_le hx₂ hw (by omega)))
      · rw [chainSupport_insert, hL]
        refine union_subset ?_ (Subset.refl _)
        rw [hcs]
        exact (isOnFace_iff_subset.1 h2).trans (isOnFace_iff_subset.1 (htop x₂ hx₂))
  have hbij : (upCandidates lab σ).card = (signedSupport x₂ \ signedSupport x₁).card := by
    symm
    refine card_bij (fun p _ => ofSignedSet (insert p (signedSupport x₁))) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hp2, hp1⟩ := mem_sdiff.1 hp
      have hsub : insert p (signedSupport x₁) ⊆ signedSupport x₂ :=
        insert_subset hp2 (isOnFace_iff_subset.1 h12)
      have hS := signedSupport_ofSignedSet_of_subset hsub
      rw [hchar]
      refine ⟨isOnFace_iff_subset.2 ?_, isOnFace_iff_subset.2 ?_, ?_⟩
      · rw [hS]
        exact subset_insert _ _
      · rw [hS]
        exact hsub
      · rw [hS, card_insert_of_notMem hp1, hc₁]
        omega
    · intro p hp p' hp' he
      have hS := signedSupport_ofSignedSet_of_subset
        (insert_subset (mem_sdiff.1 hp).1 (isOnFace_iff_subset.1 h12))
      have hS' := signedSupport_ofSignedSet_of_subset
        (insert_subset (mem_sdiff.1 hp').1 (isOnFace_iff_subset.1 h12))
      have hc := congrArg signedSupport he
      rw [hS, hS'] at hc
      have hpm : p ∈ insert p' (signedSupport x₁) := by
        rw [← hc]
        exact mem_insert_self p _
      rcases mem_insert.1 hpm with h' | h'
      · exact h'
      · exact absurd h' (mem_sdiff.1 hp).2
    · intro z hz
      obtain ⟨h1, h2, hzc⟩ := (hchar z).1 hz
      have hd : (signedSupport z \ signedSupport x₁).card = 1 := by
        rw [card_sdiff_of_subset (isOnFace_iff_subset.1 h1), hzc, hc₁]
        omega
      obtain ⟨p, hp⟩ := card_eq_one.1 hd
      have hpz : p ∈ signedSupport z \ signedSupport x₁ := by
        rw [hp]
        exact mem_singleton_self p
      refine ⟨p, mem_sdiff.2 ⟨isOnFace_iff_subset.1 h2 (mem_sdiff.1 hpz).1,
        (mem_sdiff.1 hpz).2⟩, ?_⟩
      have heq : insert p (signedSupport x₁) = signedSupport z := by
        refine eq_of_subset_of_card_le
          (insert_subset (mem_sdiff.1 hpz).1 (isOnFace_iff_subset.1 h1)) ?_
        rw [card_insert_of_notMem (mem_sdiff.1 hpz).2, hzc, hc₁]
        omega
      exact signedSupport_injective ((signedSupport_ofSignedSet_of_subset heq.subset).trans heq)
  rw [hbij, card_sdiff_of_subset (isOnFace_iff_subset.1 h12), hc₁, hc₂]
  omega

theorem covered_singleton_zero : IsCoveredChain lab {(0 : Fin n → SignType)} := by
  classical
  refine ⟨fun x hx y hy => ?_, singleton_nonempty _, ?_⟩
  · rw [mem_singleton.1 hx, mem_singleton.1 hy]
    exact Or.inl (isOnFace_refl _)
  · rw [chainSupport, singleton_biUnion, signedSupport_zero]
    exact empty_subset _

theorem degree_covered (h0 : ∀ x, (lab x).2 ≠ 0)
    (hanti : ∀ x, x ≠ 0 → lab (-x) = negPair (lab x))
    (hcomp : ∀ x y, IsOnFace x y → x ≠ y → lab x ≠ negPair (lab y))
    [DecidableRel (chainGraph lab).Adj] {σ : Finset (Fin n → SignType)}
    (hσ : IsCoveredChain lab σ) :
    (chainGraph lab).degree σ = if σ = {0} then 1 else 2 := by
  classical
  rw [degree_eq hanti hσ]
  by_cases hs : σ = {0}
  · rw [ite_eq_left hs]
    have htop : ∀ x ∈ σ, IsOnFace x 0 := fun x hx => by
      rw [hs, mem_singleton] at hx
      rw [hx]
      exact isOnFace_refl _
    have hy : (0 : Fin n → SignType) ∈ σ := by
      rw [hs]
      exact mem_singleton_self _
    have hc : σ.card = (signedSupport (0 : Fin n → SignType)).card + 1 := by
      rw [hs, signedSupport_zero, card_singleton, card_empty]
    have hl : (labelSet lab σ).card = (signedSupport (0 : Fin n → SignType)).card + 1 := by
      rw [signedSupport_zero, card_empty, hs, labelSet, image_singleton, card_singleton]
    rw [card_upCandidates_full_succ h0 hcomp hσ hy htop hc hl,
      card_filter_isAntipodalEdge_of_not fun h => h.1 hy]
    have hd : downCandidates lab σ = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx => ?_
      obtain ⟨hxσ, hne, -⟩ := mem_filter.1 hx
      rw [hs] at hxσ hne
      rw [mem_singleton.1 hxσ, erase_singleton] at hne
      exact not_nonempty_empty hne
    rw [hd, card_empty]
  · rw [ite_eq_right hs]
    obtain ⟨y, hy, htop⟩ := hσ.1.exists_top hσ.2.1
    have hcs := chainSupport_eq_of_top hy htop
    obtain ⟨b1, b2, b3⟩ := hσ.card_bounds hy htop
    have hk : 1 ≤ (signedSupport y).card := by
      by_contra hk0
      have hk0' : (signedSupport y).card = 0 := by omega
      have hy0 : y = 0 := eq_zero_of_signedSupport_eq_empty (card_eq_zero.1 hk0')
      refine hs (eq_singleton_iff_unique_mem.2 ⟨hy0 ▸ hy, fun x hx => ?_⟩)
      rw [← hy0]
      exact card_le_one.1 (by omega) x hx y hy
    rcases (by omega : σ.card = (signedSupport y).card + 1 ∨ σ.card = (signedSupport y).card)
      with hc | hc
    · rw [card_filter_isAntipodalEdge_of_not fun h => by rw [hcs] at h; omega]
      rcases (by omega : (labelSet lab σ).card = (signedSupport y).card + 1 ∨
        (labelSet lab σ).card = (signedSupport y).card) with hl | hl
      · rw [card_upCandidates_full_succ h0 hcomp hσ hy htop hc hl,
          card_downCandidates_full_succ hσ hy htop hc hl hk]
      · rw [card_upCandidates_full_eq hσ htop hc hl, card_downCandidates_full_eq hσ hy htop hc hl]
    · rw [downCandidates_eq_empty hσ hy htop hc, card_empty]
      by_cases h0σ : (0 : Fin n → SignType) ∈ σ
      · rw [card_upCandidates_of_zero_mem hσ hy htop hc h0σ,
          card_filter_isAntipodalEdge_of_not fun h => h.1 h0σ]
      · rw [card_upCandidates_of_zero_notMem hσ hy htop hc h0σ,
          card_filter_isAntipodalEdge_of hσ h0σ (by rw [hcs]; exact hc)]

theorem false_of_antipodal_labelling (h0 : ∀ x, (lab x).2 ≠ 0)
    (hanti : ∀ x, x ≠ 0 → lab (-x) = negPair (lab x))
    (hcomp : ∀ x y, IsOnFace x y → x ≠ y → lab x ≠ negPair (lab y)) : False := by
  classical
  have key := (chainGraph lab).even_card_odd_degree_vertices
  have e : (univ.filter fun σ => Odd ((chainGraph lab).degree σ)) = {{0}} := by
    ext σ
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro hodd
      by_contra hne
      by_cases hσ : IsCoveredChain lab σ
      · rw [degree_covered h0 hanti hcomp hσ, ite_eq_right hne] at hodd
        have := Nat.odd_iff.1 hodd
        omega
      · have hd : (chainGraph lab).degree σ = 0 := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree, card_eq_zero]
          refine eq_empty_of_forall_notMem fun τ hτ => hσ (covered_of_adj (τ := τ) hanti ?_)
          rwa [SimpleGraph.mem_neighborFinset] at hτ
        rw [hd] at hodd
        have := Nat.odd_iff.1 hodd
        omega
    · intro hσ
      rw [hσ, degree_covered h0 hanti hcomp covered_singleton_zero, ite_eq_left rfl]
      exact odd_one
  rw [e, card_singleton] at key
  have := Nat.even_iff.1 key
  omega

def signOfInt (a : ℤ) : SignType := if 0 < a then 1 else -1

theorem octahedral_tucker : ∀ (n m : ℕ) (lab : (Fin n → SignType) → ℤ),
    (∀ x, x ≠ 0 → lab x ≠ 0 ∧ (lab x).natAbs ≤ m ∧ lab (-x) = -lab x) →
    (∀ x y, x ≠ 0 → x ≠ y → (∀ j, x j ≠ 0 → y j = x j) → lab x ≠ -lab y) → n ≤ m := by
  classical
  intro n m lab hlab hnc
  by_contra hlt
  push Not at hlt
  have hbound : ∀ x, x ≠ 0 → (lab x).natAbs - 1 < n := fun x hx => by
    have := (hlab x hx).2.1
    omega
  have hpos : ∀ x, x ≠ 0 → 0 < (lab x).natAbs := fun x hx => Int.natAbs_pos.2 (hlab x hx).1
  let lab' : (Fin n → SignType) → Fin n × SignType := fun x =>
    if hx : x = 0 then (⟨n - 1, by omega⟩, 1)
    else (⟨(lab x).natAbs - 1, hbound x hx⟩, signOfInt (lab x))
  have e0 : lab' 0 = (⟨n - 1, by omega⟩, 1) := dite_eq_left rfl
  have e1 : ∀ x (hx : x ≠ 0),
      lab' x = (⟨(lab x).natAbs - 1, hbound x hx⟩, signOfInt (lab x)) :=
    fun x hx => dite_eq_right hx
  refine false_of_antipodal_labelling (lab := lab') (fun x => ?_) (fun x hx => ?_)
    fun x y hxy hne => ?_
  · by_cases hx : x = 0
    · rw [hx, e0]
      show (1 : SignType) ≠ 0
      decide
    · rw [e1 x hx]
      show signOfInt (lab x) ≠ 0
      unfold signOfInt
      split_ifs <;> decide
  · have hx' : -x ≠ 0 := fun h => hx (neg_eq_zero_iff_eq_zero.1 h)
    have hl : lab (-x) = -lab x := (hlab x hx).2.2
    have hne0 := (hlab x hx).1
    rw [e1 x hx, e1 (-x) hx']
    refine Prod.ext (Fin.ext ?_) ?_
    · show (lab (-x)).natAbs - 1 = (lab x).natAbs - 1
      rw [hl, Int.natAbs_neg]
    · show signOfInt (lab (-x)) = -signOfInt (lab x)
      rw [hl]
      unfold signOfInt
      split_ifs <;> first | omega | decide
  · intro he
    by_cases hx : x = 0
    · have hy : y ≠ 0 := fun h => hne (hx.trans h.symm)
      rw [hx, e0, e1 y hy] at he
      have h1 := congrArg (fun p : Fin n × SignType => (p.1 : ℕ)) he
      simp only [negPair] at h1
      have := (hlab y hy).2.1
      have := hpos y hy
      omega
    · have hy : y ≠ 0 := by
        intro h
        apply hx
        funext j
        by_contra hj
        have := hxy j hj
        rw [h] at this
        exact hj this.symm
      rw [e1 x hx, e1 y hy] at he
      have h1 := congrArg (fun p : Fin n × SignType => (p.1 : ℕ)) he
      have h2 := congrArg Prod.snd he
      simp only [negPair] at h1 h2
      have hax := hpos x hx
      have hay := hpos y hy
      have habs : (lab x).natAbs = (lab y).natAbs := by omega
      rcases Int.natAbs_eq_natAbs_iff.1 habs with h | h
      · rw [h] at h2
        unfold signOfInt at h2
        split_ifs at h2
      · exact hnc x y hx hne hxy h

end B0162
