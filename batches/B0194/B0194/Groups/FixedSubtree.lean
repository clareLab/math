module

public import B0194.Groups.FiniteOrbits

@[expose] public noncomputable section

namespace B0194.TreeAction

open scoped Classical

universe u

variable {G : Type u} [Group G] (T : TreeAction G)

def HasFiniteOrbitsOnInfiniteEdges : Prop :=
  ∀ x y : T.V, T.graph.Adj x y → Infinite ↥(T.stab x ⊓ T.stab y) →
    (Set.range fun g : T.stab x => (g : G) • y).Finite

variable {T}

theorem finite_orbit_trans {x y z : T.V}
    (hz : (Set.range fun g : T.stab x => (g : G) • z).Finite)
    (hy : (Set.range fun g : T.stab z => (g : G) • y).Finite) :
    (Set.range fun g : T.stab x => (g : G) • y).Finite := by
  let S := Set.range fun g : T.stab x => (g : G) • z
  let r : S → T.stab x := fun s => s.2.choose
  have : Finite S := hz.to_subtype
  refine (Set.finite_iUnion fun s : S => hy.image ((r s : G) • ·)).subset ?_
  rintro _ ⟨g, rfl⟩
  let s : S := ⟨(g : G) • z, g, rfl⟩
  have hr : (r s : G) • z = (g : G) • z := s.2.choose_spec
  have hk : (r s : G)⁻¹ * g ∈ T.stab z := by
    change ((r s : G)⁻¹ * g) • z = z
    rw [mul_smul, ← hr, inv_smul_smul]
  refine Set.mem_iUnion.mpr ⟨s, _, ⟨⟨_, hk⟩, rfl⟩, ?_⟩
  change (r s : G) • (((r s : G)⁻¹ * g) • y) = (g : G) • y
  rw [← mul_smul, mul_inv_cancel_left]

theorem HasFiniteOrbitsOnInfiniteEdges.vertices (h : T.HasFiniteOrbitsOnInfiniteEdges)
    (x y : T.V) (K : Subgroup G) [Infinite K] (hx : K ≤ T.stab x) (hy : K ≤ T.stab y) :
    (Set.range fun g : T.stab x => (g : G) • y).Finite := by
  suffices ∀ n : ℕ, ∀ w : T.V, T.graph.dist x w ≤ n → K ≤ T.stab w →
      (Set.range fun g : T.stab x => (g : G) • w).Finite from
    this _ y le_rfl hy
  intro n
  induction n with
  | zero =>
    intro w hw _
    have he : x = w := by
      by_contra hn
      exact (not_lt.mpr hw) (T.isTree.connected.pos_dist_of_ne hn)
    subst w
    refine (Set.finite_singleton x).subset ?_
    rintro _ ⟨g, rfl⟩
    exact g.2
  | succ n ih =>
    intro w hw hkw
    obtain ⟨p, _, hp⟩ := T.isTree.connected.exists_path_of_dist w x
    cases p with
    | nil => exact ih _ (by rw [SimpleGraph.dist_self]; omega) hkw
    | @cons _ z _ ha q =>
      rw [SimpleGraph.Walk.length_cons, SimpleGraph.dist_comm] at hp
      have hd : T.graph.dist x z + 1 = T.graph.dist x w := by
        have hl : T.graph.dist x z ≤ q.length := by
          rw [SimpleGraph.dist_comm]
          exact SimpleGraph.dist_le q
        rcases T.isTree.dist_eq_dist_add_one_of_adj x ha with he | he <;> omega
      have hz : K ≤ T.stab z := by
        intro g hg
        have hgx : g • x = x := hx hg
        have hgw : g • w = w := hkw hg
        have ha' := T.adj_smul g ha
        rw [hgw] at ha'
        have hd' := T.dist_smul g x z
        rw [hgx] at hd'
        exact eq_of_adj_of_dist_succ T.isTree ha' ha (by rw [hd']; exact hd) hd
      have : Infinite ↥(T.stab z ⊓ T.stab w) :=
        Infinite.of_injective _ (Subgroup.inclusion_injective (le_inf hz hkw))
      exact finite_orbit_trans (ih z (by omega) hz) (h z w ha.symm inferInstance)

end B0194.TreeAction

namespace B0194.TreeAction

universe u

variable {G : Type u} [Group G] {T : TreeAction G}

def IsGeometric (T : TreeAction G) : T.Position → Prop
  | .vertex _ => True
  | .midpoint e => ∃ x y, T.graph.Adj x y ∧ e = s(x, y)

theorem isGeometric_smul (v : G) {p : T.Position} (hp : T.IsGeometric p) :
    T.IsGeometric (v • p) := by
  cases p with
  | vertex => trivial
  | midpoint e =>
    obtain ⟨x, y, ha, rfl⟩ := hp
    exact ⟨_, _, T.adj_smul v ha, rfl⟩

theorem HasFiniteOrbitsOnInfiniteEdges.positions (h : T.HasFiniteOrbitsOnInfiniteEdges)
    (x : T.V) (p : T.Position) (hp : T.IsGeometric p)
    (K : Subgroup G) [Infinite K] (hx : K ≤ T.stab x) (hk : K ≤ MulAction.stabilizer G p) :
    (Set.range fun g : T.stab x => (g : G) • p).Finite := by
  cases p with
  | vertex y =>
    have hy : K ≤ T.stab y := fun _ hg => Position.vertex.inj (T := T) (hk hg)
    refine ((h.vertices x y K hx hy).image (Position.vertex (T := T))).subset ?_
    rintro _ ⟨g, rfl⟩
    exact ⟨_, ⟨g, rfl⟩, rfl⟩
  | midpoint e =>
    obtain ⟨y, z, ha, rfl⟩ := hp
    have hy : K ≤ T.stab y := fun g hg => (fixes_endpoints (T := T) ha (g := g) (hk hg)).1
    have hz : K ≤ T.stab z := fun g hg => (fixes_endpoints (T := T) ha (g := g) (hk hg)).2
    refine (((h.vertices x y K hx hy).prod (h.vertices x z K hx hz)).image
      fun p => Position.midpoint (T := T) s(p.1, p.2)).subset ?_
    rintro _ ⟨g, rfl⟩
    exact ⟨((g : G) • y, (g : G) • z), ⟨⟨g, rfl⟩, ⟨g, rfl⟩⟩, rfl⟩

end B0194.TreeAction
