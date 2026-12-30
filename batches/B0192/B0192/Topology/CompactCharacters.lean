module

public import B0192.Topology.CompactLoops
public import B0192.Topology.CompactHomotopy
public import B0192.LocallyIndicable.CharacterKernel

public section

namespace B0192.FundamentalInclusion

open Set Topology

universe u v

variable {X : Type u} [TopologicalSpace X] {o : X} {A U : Set X}

theorem finite_abelian_relations {G : Type u} [Group G] [IsMulFG G] (N : Subgroup G) :
    ∃ S : Finset N, ∀ (D : Type v) [CommGroup D] (χ : G →* D),
      (∀ s ∈ S, χ s.val = 1) → N ≤ χ.ker := by
  classical
  let p : G →* Group.Abelianization G := Group.Abelianization.of
  let _ : IsMulFG (Group.Abelianization G) :=
    IsMulFG.of_surjective p (Group.Abelianization.surjective_of G)
  let _ : Module.Finite ℤ (Additive (Group.Abelianization G)) :=
    Module.Finite.iff_addGroup_fg.mpr (GroupFG.iff_add_fg.mp inferInstance)
  let H := N.map p
  have hf : H.FG := by
    rw [Subgroup.fg_iff_add_fg]
    exact (Submodule.fg_iff_addSubgroup_fg H.toAddSubgroup.toIntSubmodule).mp
      (isNoetherian_def.mp
        (inferInstance : IsNoetherian ℤ (Additive (Group.Abelianization G))) _)
  obtain ⟨T, ht⟩ := Group.isMulFG_iff.mp (show IsMulFG H from hf)
  choose r hr using p.subgroupMap_surjective N
  refine ⟨T.image r, ?_⟩
  intro D _ χ hχ
  let ψ := (Group.Abelianization.lift χ).comp H.subtype
  have he : Subgroup.closure (T : Set H) ≤ ψ.ker := by
    rw [Subgroup.closure_le]
    intro x hx
    rw [← hr x]
    exact hχ _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
  rw [ht] at he
  intro x hx
  exact he (Subgroup.mem_top (p.subgroupMap N ⟨x, hx⟩))

theorem finite_character_relations (hu : o ∈ U) (hc : IsCompact (closure U))
    (H : Subgroup (FundamentalGroup U ⟨o, hu⟩)) (hf : H.FG)
    (hs : Function.Surjective ((ambient hu).comp H.subtype)) :
    ∃ B : Set X, IsCompact B ∧ ∃ h : U ⊆ B,
      ∀ (D : Type v) [CommGroup D] (χ : FundamentalGroup B ⟨o, h hu⟩ →* D),
        ∃ ψ : FundamentalGroup X o →* D,
          ∀ g : H, ψ (ambient hu g.val) = χ (inclusion hu h g.val) := by
  let _ : IsMulFG H := hf
  let f := (ambient hu).comp H.subtype
  obtain ⟨S, he⟩ := finite_abelian_relations.{u, v} f.ker
  choose K hk hm using fun g : S =>
    exists_compact_nullhomotopy hu g.val.val.val (MonoidHom.mem_ker.mp g.val.2)
  let B := closure U ∪ ⋃ g : S, K g
  have h : U ⊆ B := subset_closure.trans subset_union_left
  refine ⟨B, hc.union (isCompact_iUnion hk), h, ?_⟩
  intro D _ χ
  let φ := χ.comp ((inclusion hu h).comp H.subtype)
  have hp : f.ker ≤ φ.ker := by
    apply he D
    intro g hg
    let i : S := ⟨g, hg⟩
    change χ (inclusion hu h i.val.val.val) = 1
    rw [hm i B h ((subset_iUnion K i).trans subset_union_right), map_one]
  let d : {φ : H →* D // f.ker ≤ φ.ker} := ⟨φ, hp⟩
  refine ⟨f.liftOfSurjective hs d, fun g => ?_⟩
  exact f.liftOfRightInverse_comp_apply _ _ d g

theorem exists_fg_intermediate [T2Space X] (hm : IsThreeManifold X)
    (ha : o ∈ A) (hc : IsCompact A) (hp : IsPathConnected A) :
    ∃ (U : Set X) (h : A ⊆ U), IsOpen U ∧ IsPathConnected U ∧ IsCompact (closure U) ∧
      ∃ H : Subgroup (FundamentalGroup U ⟨o, h ha⟩), H.FG ∧ (inclusion ha h).range ≤ H := by
  let _ := hm.locallyCompact
  let _ := hm.locallyPathConnected
  obtain ⟨L, hl, hal, _⟩ := exists_compact_between hc isOpen_univ (subset_univ _)
  let U := pathComponentIn (interior L) o
  have hu : IsOpen U := isOpen_interior.pathComponentIn _
  have h : A ⊆ U := hp.subset_pathComponentIn ha hal
  have hpu : IsPathConnected U := isPathConnected_pathComponentIn (hal ha)
  have hcu := hl.of_isClosed_subset (isClosed_closure (s := U))
    (closure_minimal (pathComponentIn_subset.trans interior_subset) hl.isClosed)
  let _ := isPathConnected_iff_pathConnectedSpace.mp hpu
  let _ := isCompact_iff_compactSpace.mp hc
  have hm' : IsThreeManifold U := hm.of_localHomeomorph
    hu.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  obtain ⟨V, _, hv, _, H, hf, he⟩ := hm'.exists_fg_of_compact ⟨o, h ha⟩ _
    (isCompact_range (continuous_inclusion h))
  refine ⟨U, h, hu, hpu, hcu, H, hf, ?_⟩
  rintro _ ⟨g, rfl⟩
  obtain ⟨p, hg⟩ := Path.Homotopic.Quotient.mk_surjective g.asHom
  change inclusion ha h (FundamentalGroup.fromPath g.asHom) ∈ H
  rw [← hg]
  exact he (p.map (continuous_inclusion h)) (fun t => hv ⟨p t, rfl⟩)

theorem compact_character_extension [T2Space X] (hm : IsThreeManifold X)
    (ha : o ∈ A) (hc : IsCompact A) (hp : IsPathConnected A)
    (hs : Function.Surjective (ambient ha)) :
    ∃ B : Set X, IsCompact B ∧ ∃ h : A ⊆ B,
      ∀ (D : Type v) [CommGroup D] (χ : FundamentalGroup B ⟨o, h ha⟩ →* D),
        ∃! ψ : FundamentalGroup X o →* D,
          ∀ g, ψ (ambient ha g) = χ (inclusion ha h g) := by
  obtain ⟨U, h, _, _, hu, H, hf, he⟩ := exists_fg_intermediate hm ha hc hp
  have hs' : Function.Surjective ((ambient (h ha)).comp H.subtype) := by
    intro y
    obtain ⟨g, rfl⟩ := hs y
    exact ⟨⟨inclusion ha h g, he ⟨g, rfl⟩⟩, ambient_inclusion ha h g⟩
  obtain ⟨B, hb, k, hk⟩ := finite_character_relations.{u, v} (h ha) hu H hf hs'
  refine ⟨B, hb, h.trans k, ?_⟩
  intro D _ χ
  obtain ⟨ψ, hψ⟩ := hk D χ
  have hh (g) : ψ (ambient ha g) = χ (inclusion ha (h.trans k) g) := by
    rw [← ambient_inclusion ha h g, ← inclusion_inclusion ha h k g]
    exact hψ ⟨inclusion ha h g, he ⟨g, rfl⟩⟩
  refine ⟨ψ, hh, ?_⟩
  intro φ hφ
  apply MonoidHom.ext
  intro y
  obtain ⟨g, rfl⟩ := hs y
  exact (hφ g).trans (hh g).symm

theorem surjective_character_iff [T2Space X] (hm : IsThreeManifold X)
    (ha : o ∈ A) (hc : IsCompact A) (hp : IsPathConnected A)
    (hs : Function.Surjective (ambient ha)) :
    (∃ ψ : FundamentalGroup X o →* Multiplicative ℤ, Function.Surjective ψ) ↔
      ∀ (B : Set X) (h : A ⊆ B), IsCompact B →
        ∃ χ : FundamentalGroup B ⟨o, h ha⟩ →* Multiplicative ℤ,
          Function.Surjective (χ.comp (inclusion ha h)) := by
  constructor
  · rintro ⟨ψ, hψ⟩ B h _
    refine ⟨ψ.comp (ambient (h ha)), ?_⟩
    intro y
    obtain ⟨g, rfl⟩ := (hψ.comp hs) y
    exact ⟨g, congrArg ψ (ambient_inclusion ha h g)⟩
  intro hh
  obtain ⟨B, hb, h, he⟩ := compact_character_extension hm ha hc hp hs
  obtain ⟨χ, hχ⟩ := hh B h hb
  obtain ⟨ψ, hψ, _⟩ := he (Multiplicative ℤ) χ
  refine ⟨ψ, fun y => ?_⟩
  obtain ⟨g, hg⟩ := hχ y
  exact ⟨ambient ha g, (hψ g).trans hg⟩

end B0192.FundamentalInclusion
