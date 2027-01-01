module

public import B0198.Cohomology.SubgroupRestriction
public import B0198.Cohomology.Support

public section

namespace B0198.Cohomology

theorem IsBoundary.of_sub {G A : Type} [Group G] [TopologicalSpace G] [AddCommGroup A]
    [DistribMulAction G A] {a b : G → G → A} (h : IsBoundary (a - b))
    (hb : IsBoundary b) : IsBoundary a := by
  simpa only [sub_add_cancel] using h.add hb

theorem quadraticObstruction : Statements.QuadraticObstruction := by
  intro K L _ _ _ _ X c hc n hn hb
  let _ : DistribMulAction Gal(L/K) X.A := X.act
  obtain ⟨J, H, oj, oh, le, hi, sj, sh⟩ :=
    sylowDescent K L X.A c hc n hn hb
  have ho : IsOpen (J.subgroupOf H : Set H) := oj.preimage continuous_subtype_val
  have hv := DiscreteModule.firstVanishing_restrict (X := X) (J := J) (H := H) le
    (subgroupHilbertNinety J oj)
  obtain ⟨x, hx, ex⟩ := DiscreteModule.factor_of_split
    (X := X.restrict H) (H := J.subgroupOf H) ho hi hv
    (DiscreteModule.restriction_cocycle (X := X) H hc)
    (DiscreteModule.restriction_split (X := X) H sj)
  refine ⟨J, H, oj, oh, le, hi, x, fun g hg => hx ⟨g, hg⟩ trivial, ex, ?_⟩
  intro τ hτ eτ y hy e
  have hy' : (X.restrict H).Invariants (J.subgroupOf H) y :=
    fun g hg => hy g.val hg
  have b : IsBoundary ((X.restrict H).factorSet (J.subgroupOf H) x) := by
    rw [e]
    exact DiscreteModule.boundary_of_norm (X := X.restrict H) (H := J.subgroupOf H)
      ho hi (τ := ⟨τ, hτ⟩) eτ hy'
  exact sh (ex.of_sub b)

end B0198.Cohomology
