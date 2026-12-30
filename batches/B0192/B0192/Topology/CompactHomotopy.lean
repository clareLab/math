module

public import B0192.Topology.ManifoldCover

@[expose] public section

namespace B0192

open Set Topology

universe u

variable {X : Type u} [TopologicalSpace X] {o : X} {A B C : Set X}

namespace FundamentalInclusion

noncomputable def ambient (ha : o ∈ A) : FundamentalGroup A ⟨o, ha⟩ →* FundamentalGroup X o :=
  FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ ⟨o, ha⟩

noncomputable def inclusion (ha : o ∈ A) (h : A ⊆ B) :
    FundamentalGroup A ⟨o, ha⟩ →* FundamentalGroup B ⟨o, h ha⟩ :=
  FundamentalGroup.map ⟨Set.inclusion h, continuous_inclusion h⟩ ⟨o, ha⟩

theorem ambient_inclusion (ha : o ∈ A) (h : A ⊆ B) (g : FundamentalGroup A ⟨o, ha⟩) :
    ambient (h ha) (inclusion ha h g) = ambient ha g := by
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective g.asHom
  change ambient (h ha) (inclusion ha h (FundamentalGroup.fromPath g.asHom)) =
    ambient ha (FundamentalGroup.fromPath g.asHom)
  rw [← hp]
  rfl

theorem inclusion_inclusion (ha : o ∈ A) (h : A ⊆ B) (k : B ⊆ C)
    (g : FundamentalGroup A ⟨o, ha⟩) :
    inclusion (h ha) k (inclusion ha h g) = inclusion ha (h.trans k) g := by
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective g.asHom
  change inclusion (h ha) k (inclusion ha h (FundamentalGroup.fromPath g.asHom)) =
    inclusion ha (h.trans k) (FundamentalGroup.fromPath g.asHom)
  rw [← hp]
  rfl

theorem mem_range_of_loop (ha : o ∈ A) (p : Path o o) (hp : ∀ t, p t ∈ A) :
    FundamentalGroup.fromPath (.mk p) ∈ (ambient ha).range := by
  let a : A := ⟨o, ha⟩
  let q : Path a a := ⟨⟨fun t => ⟨p t, hp t⟩, p.continuous.subtype_mk _⟩,
    Subtype.ext p.source, Subtype.ext p.target⟩
  exact ⟨FundamentalGroup.fromPath (.mk q), rfl⟩

theorem exists_compact_surjective (o : X) [IsMulFG (FundamentalGroup X o)] :
    ∃ (A : Set X) (ha : o ∈ A), IsCompact A ∧ IsPathConnected A ∧
      Function.Surjective (ambient ha) := by
  obtain ⟨S, hs⟩ := Group.isMulFG_iff.mp (inferInstance : IsMulFG (FundamentalGroup X o))
  choose p hp using fun g : S => Path.Homotopic.Quotient.mk_surjective g.val.asHom
  let A := insert o (⋃ g : S, range (p g))
  have ha : o ∈ A := mem_insert _ _
  refine ⟨A, ha, (isCompact_iUnion (fun g : S => isCompact_range (p g).continuous)).insert _,
    ⟨o, ha, ?_⟩, ?_⟩
  · intro y hy
    rcases hy with rfl | hy
    · exact JoinedIn.refl ha
    obtain ⟨g, t, rfl⟩ := mem_iUnion.mp hy
    refine ⟨((p g).subpath 0 t).cast (p g).source.symm rfl, fun s => ?_⟩
    have h : (p g).subpath 0 t s ∈ range ((p g).subpath 0 t) := ⟨s, rfl⟩
    rw [Path.range_subpath] at h
    exact mem_insert_of_mem _ (mem_iUnion.mpr ⟨g, image_subset_range _ _ h⟩)
  have h : Subgroup.closure (S : Set (FundamentalGroup X o)) ≤ (ambient ha).range := by
    rw [Subgroup.closure_le]
    intro g hg
    let i : S := ⟨g, hg⟩
    have hh := mem_range_of_loop ha (p i)
      (fun t => mem_insert_of_mem _ (mem_iUnion.mpr ⟨i, t, rfl⟩))
    rw [hp i] at hh
    exact hh
  rw [hs] at h
  exact fun g => h (Subgroup.mem_top g)

theorem exists_compact_nullhomotopy (ha : o ∈ A) (g : FundamentalGroup A ⟨o, ha⟩)
    (hg : ambient ha g = 1) :
    ∃ K : Set X, IsCompact K ∧ ∀ (B : Set X) (h : A ⊆ B), K ⊆ B → inclusion ha h g = 1 := by
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective g.asHom
  have he : Path.Homotopic.Quotient.mk (p.map continuous_subtype_val) =
      Path.Homotopic.Quotient.mk (Path.refl o) := by
    rw [Path.Homotopic.Quotient.mk_map p
      (⟨Subtype.val, continuous_subtype_val⟩ : C(A, X)), hp]
    exact congrArg FundamentalGroup.toPath hg
  obtain ⟨F⟩ := Path.Homotopic.Quotient.exact he
  refine ⟨range F, isCompact_range F.continuous, ?_⟩
  intro B h hk
  let q := p.map (continuous_inclusion h)
  let H : Path.Homotopy q (Path.refl (⟨o, h ha⟩ : B)) :=
    { toFun := fun z => ⟨F z, hk ⟨z, rfl⟩⟩
      continuous_toFun := F.continuous.subtype_mk _
      map_zero_left := fun t => Subtype.ext (F.map_zero_left t)
      map_one_left := fun t => Subtype.ext (F.map_one_left t)
      prop' := fun t z hz => Subtype.ext (F.prop' t z hz) }
  change inclusion ha h (FundamentalGroup.fromPath g.asHom) = 1
  rw [← hp]
  exact congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.mpr
    (show q.Homotopic (Path.refl _) from ⟨H⟩))

end FundamentalInclusion

end B0192
