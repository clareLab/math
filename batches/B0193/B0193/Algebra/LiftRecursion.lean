module

public import B0193.Statements.Main
import Mathlib.Algebra.Ring.GeomSum

public section

namespace B0193

variable {R Y G ι : Type} [CommRing R] [AddCommGroup Y] [Module R Y] [Group G]

theorem conjugate_power (e : Multiplicative Y →* G) (g : G) (c : Module.End R Y)
    (h : ∀ u : Y, g * e (.ofAdd u) = e (.ofAdd (c u)) * g) (k : ℕ) (u : Y) :
    g ^ k * e (.ofAdd u) = e (.ofAdd ((c ^ k) u)) * g ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ' g, pow_succ' c, mul_assoc, ih, ← mul_assoc, h, mul_assoc]
    rfl

theorem lift_power (e : Multiplicative Y →* G) (g : G) (c : Module.End R Y)
    (h : ∀ u : Y, g * e (.ofAdd u) = e (.ofAdd (c u)) * g) (k : ℕ) (u : Y) :
    (e (.ofAdd u) * g) ^ k =
      e (.ofAdd ((∑ j ∈ Finset.range k, c ^ j) u)) * g ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, pow_succ, Finset.sum_range_succ, LinearMap.add_apply,
      ofAdd_add, map_mul, mul_assoc, ← mul_assoc (g ^ k), conjugate_power e g c h]
    simp only [mul_assoc]

theorem map_relations (c : Module.End R Y) (y : ι → Y) (k : ℕ) :
    let N := ∑ j ∈ Finset.range k, c ^ j
    relations (c ^ k) (N ∘ y) = (relations c y).map N := by
  intro N
  unfold relations
  have he : N.comp (c - 1) = c ^ k - 1 := geom_sum_mul c k
  rw [Submodule.map_sup, Submodule.map_span, ← LinearMap.range_comp, he, Set.range_comp]

theorem lift_recursion : Statements.LiftRecursion := by
  intro R Y G ι _ _ _ _ e _ g c h y k
  exact ⟨(⇑(∑ j ∈ Finset.range k, c ^ j)) ∘ y, fun i => lift_power e g c h k (y i),
    map_relations c y k⟩

end B0193
