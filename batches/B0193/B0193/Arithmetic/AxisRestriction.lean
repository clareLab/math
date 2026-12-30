module

public import B0193.Arithmetic.AxisFixedField
public import B0193.Arithmetic.AbsoluteTransport
import Mathlib.Topology.Maps.Proper.Basic

public section

namespace B0193

private theorem axis_coordinates {p : ℕ} [Fact p.Prime] {D G : Type} [CommGroup D]
    [TopologicalSpace D] [DiscreteTopology D] [Group G] [TopologicalSpace G]
    (q : G →* Multiplicative (PadicInt p) × D) (cq : Continuous q) (n : ℕ)
    (h : ∀ g, g ∈ axisSubgroup q n) :
    ∃ π : G →* Multiplicative (PadicInt p), Continuous π ∧
      ∀ g, axisHom p D n (π g) = q g := by
  let C := Multiplicative (PadicInt p)
  let : T2Space C := inferInstanceAs (T2Space (PadicInt p))
  let : CompactSpace C := inferInstanceAs (CompactSpace (PadicInt p))
  let a := axisHom p D n
  have ha := axis_injective p D n
  choose t ht using show ∀ g, ∃ y, a y = q g from h
  let π : G →* C := {
    toFun := t
    map_one' := ha (by rw [ht, map_one, map_one])
    map_mul' := fun x y => ha (by rw [ht, map_mul, map_mul, ht, ht]) }
  refine ⟨π, ?_, ht⟩
  have ca : Continuous a := by
    have hc : Continuous (fun x : PadicInt p => (p : PadicInt p) ^ n * x) :=
      continuous_const.mul continuous_id
    exact hc.prodMk (continuous_const (y := (1 : D)))
  apply continuous_of_isClosed_graph
  have he : Function.graph π = {z : G × C | q z.1 = a z.2} := by
    ext z
    change t z.1 = z.2 ↔ q z.1 = a z.2
    rw [← ht, ha.eq_iff]
  rw [he]
  exact isClosed_eq (cq.comp continuous_fst) (ca.comp continuous_snd)

private theorem axis_layer {p : ℕ} [Fact p.Prime] (D : Type) [CommGroup D]
    (n j : ℕ) (x : Multiplicative (PadicInt p)) :
    (∃ y : PadicInt p, x.toAdd = ↑(p ^ j : ℕ) * y) ↔
      axisHom p D n x ∈ (axisHom p D (n + j)).range := by
  have e (y : PadicInt p) :
      axisHom p D n (.ofAdd (↑(p ^ j : ℕ) * y)) = axisHom p D (n + j) (.ofAdd y) := by
    simp [axisHom, Nat.cast_pow, pow_add, mul_assoc]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨.ofAdd y, (e y).symm.trans (congrArg (axisHom p D n)
      (congrArg (@Multiplicative.ofAdd (PadicInt p)) hy.symm))⟩
  · rintro ⟨y, hy⟩
    exact ⟨y.toAdd, congrArg Multiplicative.toAdd
      (axis_injective p D n (hy.symm.trans (e y.toAdd).symm))⟩

theorem axis_restriction : Statements.AxisRestriction := by
  intro p hp K Ω _ _ _ _ _ D _ _ _ _ q cq sq n E f
  have he : E.fixingSubgroup = axisSubgroup q n := (axis_fixed_field p K Ω D q cq n).1
  let : IsAlgClosure E Ω :=
    ⟨IsAlgClosure.isAlgClosed K, ⟨fun x =>
      IsAlgebraic.tower_top E (Algebra.IsAlgebraic.isAlgebraic x : IsAlgebraic K x)⟩⟩
  have cf := (absolute_transport E K Ω (RingEquiv.refl Ω) f (fun _ _ => rfl)).1
  obtain ⟨π, cπ, hπ⟩ := axis_coordinates (q.comp f) (cq.comp cf) n fun g =>
    show f g ∈ axisSubgroup q n from he ▸ (E.fixingSubgroupEquiv.symm g).property
  have e (g) : axisHom p D n (π g) = q (f g) := hπ g
  have ha := axis_injective p D n
  have lift (g : Ω ≃ₐ[K] Ω) (x) (hx : q g = axisHom p D n x) :
      ∃ y, f y = g ∧ π y = x := by
    have hg : g ∈ E.fixingSubgroup := he.symm ▸
      (show g ∈ axisSubgroup q n from ⟨x, hx.symm⟩)
    let y := E.fixingSubgroupEquiv ⟨g, hg⟩
    exact ⟨y, rfl, ha ((e y).trans hx)⟩
  refine ⟨π, ⟨cπ, ?_, e, ?_, ?_, ?_⟩, ?_⟩
  · intro x
    obtain ⟨g, hg⟩ := sq (axisHom p D n x)
    obtain ⟨y, _, hy⟩ := lift g x hg
    exact ⟨y, hy⟩
  · ext g
    change π g = 1 ↔ q (f g) = 1
    exact ⟨fun h => by rw [← e, h, map_one], fun h => ha (by rw [e, h, map_one])⟩
  · intro j
    ext g
    change (∃ y : PadicInt p, (π g).toAdd = ↑(p ^ j : ℕ) * y) ↔
      q (f g) ∈ (axisHom p D (n + j)).range
    rw [← e]
    exact axis_layer D n j (π g)
  · intro P
    ext x
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨f g, hg, (e g).symm⟩
    · rintro ⟨g, hg, hx⟩
      obtain ⟨y, rfl, hy⟩ := lift g x hx
      exact ⟨y, hg, hy⟩
  · intro ψ hψ
    exact MonoidHom.ext fun g => ha ((hψ.2.2.1 g).trans (e g).symm)

end B0193
