module

public import B0192.Topology.ProductComplement
public import Mathlib.Topology.Covering.FundamentalGroupCircle
public import Mathlib.Topology.Homotopy.Product

@[expose] public noncomputable section

namespace B0192.FundamentalInclusion

open Set Path.Homotopic

universe u v

def productEquiv {A : Type u} [TopologicalSpace A] {B : Type v} [TopologicalSpace B]
    (x : A) (y : B) :
    FundamentalGroup A x × FundamentalGroup B y ≃* FundamentalGroup (A × B) (x, y) where
  toFun p := FundamentalGroup.fromPath (prod p.1.asHom p.2.asHom)
  invFun q := (FundamentalGroup.fromPath (projLeft q.asHom),
    FundamentalGroup.fromPath (projRight q.asHom))
  left_inv p := Prod.ext (congrArg FundamentalGroup.fromPath (projLeft_prod p.1.asHom p.2.asHom))
    (congrArg FundamentalGroup.fromPath (projRight_prod p.1.asHom p.2.asHom))
  right_inv q := congrArg FundamentalGroup.fromPath (prod_projLeft_projRight q.asHom)
  map_mul' p q := congrArg FundamentalGroup.fromPath
    (comp_prod_eq_prod_comp q.1.asHom q.2.asHom p.1.asHom p.2.asHom).symm

abbrev Torus := AddCircle (1 : ℝ) × AddCircle (1 : ℝ)

def torusEquiv (x : Torus) :
    FundamentalGroup Torus x ≃* Multiplicative ℤ × Multiplicative ℤ :=
  (productEquiv x.1 x.2).symm.trans
    ((AddCircle.windingNumberIso x.1).prodCongr (AddCircle.windingNumberIso x.2))

variable {X : Type u} [TopologicalSpace X] {V : Set X}

def torusNeighborhoodEquiv (e : V ≃ₜ Torus × ℝ) (x : V) :
    FundamentalGroup V x ≃* Multiplicative ℤ × Multiplicative ℤ :=
  (MulEquiv.ofBijective _ (firstCoordinate_bijective e (Subset.refl V) x
    (fun _ z _ => z.2))).trans (torusEquiv _)

theorem torusNeighborhood_fg (e : V ≃ₜ Torus × ℝ) (x : V) : IsMulFG (FundamentalGroup V x) :=
  IsMulFG.of_surjective (torusNeighborhoodEquiv e x).symm.toMonoidHom
    (torusNeighborhoodEquiv e x).symm.surjective

theorem torusNeighborhood_comm (e : V ≃ₜ Torus × ℝ) (x : V)
    (a b : FundamentalGroup V x) : a * b = b * a := by
  apply (torusNeighborhoodEquiv e x).injective
  rw [map_mul, map_mul, mul_comm]

end B0192.FundamentalInclusion
