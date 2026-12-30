module

public import B0192.Topology.CompactRelations
public import B0192.Tree.RootOrder

public section

namespace B0192.FundamentalInclusion

open Set Filter

universe u

variable {X : Type u} [TopologicalSpace X] (o : X)

theorem exists_compact_generators (S : Finset (FundamentalGroup X o)) :
    ∃ (A : Set X) (ha : o ∈ A), IsCompact A ∧ ∀ g ∈ S, g ∈ (ambient ha).range := by
  choose v hv using fun g : S => Path.Homotopic.Quotient.mk_surjective g.val.asHom
  let A := insert o (⋃ g : S, range (v g))
  have ha : o ∈ A := mem_insert _ _
  refine ⟨A, ha, (isCompact_iUnion (fun g : S => isCompact_range (v g).continuous)).insert _,
    fun g hg => ?_⟩
  let i : S := ⟨g, hg⟩
  have hh := mem_range_of_loop ha (v i)
    (fun t => mem_insert_of_mem _ (mem_iUnion.mpr ⟨i, t, rfl⟩))
  rw [hv i] at hh
  exact hh

theorem exists_compact_presentation (F : Finset (FreeGroup (FundamentalGroup X o))) :
    let p : FreeGroup (FundamentalGroup X o) →* FundamentalGroup X o := FreeGroup.lift id
    ∃ (B : Set X) (_ : o ∈ B), IsCompact B ∧ ∀ (C : Set X) (ho : o ∈ C), B ⊆ C →
      ∃ q : FreeGroup (FundamentalGroup X o) →* FundamentalGroup C ⟨o, ho⟩,
        ∀ x ∈ F, ambient ho (q x) = p x ∧ (p x = 1 → q x = 1) := by
  classical
  intro p
  choose u hu using fun x : FreeGroup (FundamentalGroup X o) => finite_support_freeGroup x
  let S := F.biUnion u
  obtain ⟨A, ha, hc, he⟩ := exists_compact_generators o S
  choose v hv using fun g : S => he g.val g.2
  let t (g : FundamentalGroup X o) := if h : g ∈ S then v ⟨g, h⟩ else 1
  let a := FreeGroup.lift t
  have hh (x) (hx : x ∈ F) : ambient ha (a x) = p x := by
    apply hu x (((ambient ha).comp a).eqLocus p)
    intro g hg
    have hg' : g ∈ S := Finset.mem_biUnion.mpr ⟨x, hx, hg⟩
    change ambient ha (a (FreeGroup.of g)) = p (FreeGroup.of g)
    simp only [p, a, FreeGroup.lift_apply_of, id_eq, t, dite_eq_left hg']
    exact hv ⟨g, hg'⟩
  let T := (F.filter fun x => p x = 1).image a
  have ht : (T : Set (FundamentalGroup A ⟨o, ha⟩)) ⊆ (ambient ha).ker := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hx', he'⟩ := Finset.mem_filter.mp hx
    exact (hh x hx').trans he'
  obtain ⟨B, hb, hB, h⟩ := exists_compact_relations ha hc T ht
  refine ⟨B, hb ha, hB, fun C ho hk => ?_⟩
  let k := hb.trans hk
  refine ⟨(inclusion ha k).comp a, fun x hx => ⟨?_, fun hz => ?_⟩⟩
  · exact (ambient_inclusion ha k (a x)).trans (hh x hx)
  exact h C k hk _ (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hz⟩, rfl⟩)

end B0192.FundamentalInclusion
