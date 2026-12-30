module

public import B0192.Criteria.Powers.Product
public import B0192.Criteria.Powers.Retract
public import B0192.Criteria.Complex.Theorems

public section

namespace B0192

universe u

namespace PolygonalComplex

theorem hasTriangularDerivatives {X : PolygonalComplex.{u}} [Finite X.D]
    (k : Type u) [Field k] (h : X.IsReducible) (hn : X.HasNoProperPowers) :
    HasTriangularDerivatives k (X.projection Set.univ) (MonoidHom.id _)
      (fun d => (X.boundary d).word) := by
  intro S hs
  obtain ⟨j, hj, d, hd, he, hz⟩ :=
    exists_derivative_of_reducible k hn h Set.univ Set.finite_univ S hs (Set.subset_univ _)
  exact ⟨j, hj, d, hd, he, fun _ _ _ _ h' => h', hz⟩

theorem ker_projection_univ (X : PolygonalComplex.{u}) :
    (X.projection Set.univ).ker =
      Subgroup.normalClosure (Set.range fun d => (X.boundary d).word) := by
  rw [projection, QuotientGroup.ker_mk', relations, Set.image_univ]

end PolygonalComplex

theorem poweredProductCoherence : PoweredProductCoherence.{u} := by
  intro X Y _ _ hx hX hy hY x y A B w hl hr hw n hn G hf H k _
  obtain ⟨F, hF, hfin, q, _, ho⟩ := hf
  let i := (X.loops Set.univ x).subtype
  let j := (Y.loops Set.univ y).subtype
  obtain ⟨r, hr'⟩ := X.exists_retraction x
  obtain ⟨s, hs⟩ := Y.exists_retraction y
  let f := coprodMap i j
  let g := coprodMap r s
  have he (z) : g (f z) = z := exists_coprod_retraction i j r s hr' hs z
  have hm : IsMixed (f w) := isMixed_of_coprodMap r s (by
    change IsMixed (g (f w))
    rw [he]
    exact ⟨hl, hr⟩)
  have hp (z) (m : ℕ) (h : 2 ≤ m) (hz : f w = z ^ m) : False := by
    apply hw (g z) m h
    rw [← map_pow, ← hz, he]
  obtain ⟨a, b, hi, hb⟩ := exists_power_retraction f g he w n
  have hq : orderOf (q (b (QuotientGroup.mk (f w)))) = n := by rw [hb]; exact ho
  have hc := isCoherent_power_product (X.projection Set.univ) (Y.projection Set.univ)
    _ _ (X.projection_surjective _) (Y.projection_surjective _)
    X.ker_projection_univ Y.ker_projection_univ
    (PolygonalComplex.presentation_embedding hX (fun S _ => hx S) Set.univ Set.finite_univ)
    (PolygonalComplex.presentation_embedding hY (fun S _ => hy S) Set.univ Set.finite_univ)
    (PolygonalComplex.hasTriangularDerivatives k hx hX)
    (PolygonalComplex.hasTriangularDerivatives k hy hY)
    (f w) hm.1 hm.2 hp n hn (q.comp b) hq
  exact isCoherent_groupAlgebra_of_left k (isLeftCoherent_groupAlgebra_subgroup H
    (isLeftCoherent_groupAlgebra_of_injective a hi hc.1))


end B0192
