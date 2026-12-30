module

public import B0192.GraphRing.EdgeMap
public import B0192.Hughes.IncidenceVariation
public import B0192.CrossedProduct.SubgroupTwist

@[expose] public section

namespace B0192.CrossedProduct

universe u

open MulAction SkewLaurentSeries

variable {K G : Type u} [DivisionRing K] [Group G] (X : CrossedProduct K G)

abbrev subgroupRing (H : Subgroup (⊤ : Subgroup G)) :=
  X.sub (H.map (⊤ : Subgroup G).subtype)

inductive IsIncidenceEntry {V : Type*} [MulAction G V] (H : Subgroup (⊤ : Subgroup G))
    (x y : V) : X.subgroupRing H → Prop
  | zero : IsIncidenceEntry H x y 0
  | add {a b} : IsIncidenceEntry H x y a → IsIncidenceEntry H x y b →
      IsIncidenceEntry H x y (a + b)
  | unit (u : X.homogeneousUnits ⊤) (hu : X.degree ⊤ u ∈ H) (hx : (X.degree ⊤ u : G) • y = x)
      (a : X.subgroupRing H) (ha : a.val = X.homogeneousValue u) :
      IsIncidenceEntry H x y a

variable {X} {T : TreeAction G} {i : ∀ v : T.V, DivRep (X.sub (stabilizer G v))}
  {H : Subgroup (⊤ : Subgroup G)} {a : X.subgroupRing H}

theorem IsIncidenceEntry.twist {V : Type*} [MulAction G V] {x v : V}
    (D : DivRep (X.sub ⊤)) (χ : H →* Multiplicative ℤ) (s : X.homogeneousUnits ⊤)
    (h : X.IsIncidenceEntry H x ((X.degree ⊤ s : G) • v) a) :
    IncidenceTwist (X.degree ⊤) (X.unitHom D) χ x v s
      (X.subgroupMap D H a * (X.unitHom D s : D.D))
      (X.subgroupTwist D χ a * C 1 (X.unitHom D s : D.D)) := by
  induction h with
  | zero => rw [map_zero, map_zero, zero_mul, zero_mul]; exact .zero
  | add _ _ h h' =>
    rw [map_add, map_add, add_mul, add_mul]
    exact .add h h'
  | unit u hu hx b hb =>
    have he : X.subgroupMap D H b = X.unitHom D u := congrArg D.map (Subtype.ext hb)
    rw [he, X.subgroupTwist_homogeneous D χ u hu b hb]
    exact .unit u hu hx

theorem IsIncidenceEntry.derivation {x v : T.V} {S : Type*} [Ring S]
    (f : X.treeRing T i →+* S) (δ : X.treeRing T i →+ S) (p : T.V → S)
    (hd : ∀ (u : X.homogeneousUnits ⊤) (y : T.V),
      let a := X.treeRingOf T i (X.homogeneousValue u)
      δ a = p ((X.degree ⊤ u : G) • y) * f a - f a * p y)
    (s : X.homogeneousUnits ⊤)
    (h : X.IsIncidenceEntry H x ((X.degree ⊤ s : G) • v) a) :
    let b := X.treeRingOf T i (a.val * X.homogeneousValue s)
    δ b = p x * f b - f b * p v := by
  induction h with
  | zero => simp
  | @add a b _ _ ha hb =>
    dsimp only [Subring.coe_add] at ha hb ⊢
    rw [add_mul, map_add, map_add, ha, hb, map_add f, mul_add, add_mul]
    abel
  | unit u hu hx b hb =>
    have he := hd (u * s) v
    dsimp only at he ⊢
    rw [map_mul, Subgroup.coe_mul, mul_smul, hx, X.homogeneousValue_mul] at he
    rw [hb]
    exact he

end B0192.CrossedProduct
