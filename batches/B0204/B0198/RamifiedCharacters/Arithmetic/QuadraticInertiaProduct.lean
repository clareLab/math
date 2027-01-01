module

public import B0198.RamifiedCharacters.Algebra.InertiaProduct
public import B0198.RamifiedCharacters.Arithmetic.UnramifiedCyclicCharacter
public import B0198.RamifiedCharacters.Arithmetic.QuadraticKummer
import Mathlib.Topology.LocallyConstant.Basic

public section

namespace B0198.RamifiedCharacters

open B0198.Arithmetic NumberField Multiplicative
open scoped Pointwise

theorem quadratic_inertia_product : Statements.QuadraticInertiaProduct := by
  intro F L _ _ _ _ _ p P odd prime lies D x y hx mx hy n hn
  obtain ⟨a, ca, ma, un, ey⟩ :=
    unramified_cyclic_character F L p P odd prime lies y hy n
  obtain ⟨v, w, hw, moved⟩ := mx
  have nv : v ≠ 0 := by
    rintro rfl
    rw [map_zero, sq_eq_zero_iff] at hw
    exact moved (by rw [hw, map_zero])
  let : TopologicalSpace Binary := ⊥
  have : DiscreteTopology Binary := ⟨rfl⟩
  obtain ⟨χ, z, hz, spec⟩ := character_of_root (L := L) (Units.mk0 v nv)
  let u (g : D) := χ.val g.val
  have cu : IsLocallyConstant u := (IsLocallyConstant.of_discrete
    (id : Binary → Binary)).comp_continuous (χ.property.1.comp continuous_subtype_val)
  have ex : u x = 1 := by
    apply (binary_eq _ _).mpr
    refine iff_of_false (fun h => moved ?_) one_ne_zero
    have e := (spec x.val).mpr h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hw.trans hz.symm) with h | h
    · rw [h, e]
    rw [h, map_neg, e]
  have mu (g h : D) : u (g * h) = u g + u h := χ.property.2.1 _ _
  let r := ZMod.castHom (show 2 ∣ 2 ^ n from dvd_pow_self _ hn.ne') Binary
  let b (g : D) := u g - r (a g) * u y
  have mb (g h : D) : b (g * h) = b g + b h := by
    simp only [b, mu, ma, map_add, add_mul, add_sub_add_comm]
  have cb : IsLocallyConstant b := (cu.prodMk ca).comp (fun p => p.1 - r p.2 * u y)
  let π : D →* InertiaProduct n :=
    { toFun := fun g => (ofAdd (b g), ofAdd (a g))
      map_one' := Prod.ext (congrArg ofAdd (show b 1 = 0 by simpa using (mb 1 1).symm))
        (congrArg ofAdd (show a 1 = 0 by simpa using (ma 1 1).symm))
      map_mul' := fun g h => Prod.ext (congrArg ofAdd (mb g h)) (congrArg ofAdd (ma g h)) }
  have px : π x = inertiaBasis n := by simp [π, b, ex, un x hx, inertiaBasis]
  have py : π y = frobeniusBasis n := by simp [π, b, ey, frobeniusBasis]
  exact ⟨π, (cb.comp ofAdd).prodMk (ca.comp ofAdd), inertia_product_surjective π px py,
    px, py, fun g hg => congrArg ofAdd (un g hg)⟩

end B0198.RamifiedCharacters
