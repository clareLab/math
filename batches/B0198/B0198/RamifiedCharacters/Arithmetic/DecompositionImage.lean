module

public import B0198.RamifiedCharacters.Arithmetic.QuadraticRestriction
import Mathlib.FieldTheory.Galois.Profinite

public section

namespace B0198.RamifiedCharacters

open B0198.Arithmetic NumberField
open scoped Pointwise

theorem decomposition_image : Statements.DecompositionImage := by
  intro F L _ _ _ _ _ p P odd prime lies D x y hx mx act k Q _ hk ρ cρ
  have : CompactSpace D := isCompact_iff_compactSpace.mp
    (decomposition_closed (F := F) P).isCompact
  let I := P.inertia Gal(L/F)
  let i : I →* D := Subgroup.inclusion (Ideal.inertia_le_stabilizer _)
  have ci : Continuous i := continuous_subtype_val.subtype_mk _
  let f := ρ.comp i
  have cf : IsLocallyConstant f := cρ.comp_continuous ci
  have : Finite f.range := (cρ.range_finite.subset
    (show Set.range f ⊆ Set.range ρ from by rintro _ ⟨g, rfl⟩; exact ⟨i g, rfl⟩)).to_subtype
  let : TopologicalSpace f.range := ⊥
  have : DiscreteTopology f.range := ⟨rfl⟩
  have cr : IsLocallyConstant f.rangeRestrict := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp cf t] with s e
    exact Subtype.ext e
  have hp : IsPGroup 2 f.range := fun a => ⟨k, Subtype.ext (hk a.val)⟩
  have gen (g : D) (hg : g.val ∈ I) : ∃ n : ℕ, ρ g = ρ x ^ n := by
    have e := (inertia_generator F L p P odd prime lies).2 ⟨x.val, hx⟩ mx f.range
      f.rangeRestrict cr.continuous hp ⟨g.val, hg⟩
    obtain ⟨n, hn⟩ := mem_powers_iff_mem_zpowers.mpr e
    exact ⟨n, congrArg Subtype.val hn.symm⟩
  refine ⟨gen, fun g => ?_⟩
  obtain ⟨s, hs, t, ht, eq⟩ :=
    (decomposition_by_frobenius F L p P prime lies y.val act g.val).mp g.property
  have e := procyclic_image D.subtype continuous_subtype_val y
  obtain ⟨b, hb, eb⟩ : t ∈ D.subtype '' (procyclicSubgroup y : Set D) := e.symm ▸ ht
  let a : D := ⟨s, Ideal.inertia_le_stabilizer _ hs⟩
  have ab : g = a * b := Subtype.ext (eq.trans (congrArg (s * ·) eb.symm))
  have sub : (procyclicSubgroup y : Set D) ⊆ {z : D | ∃ n : ℕ, ρ z = ρ y ^ n} := by
    rw [procyclic_closure]
    apply closure_minimal _ (isOpen_compl_iff.mp (cρ {z | ¬ ∃ n : ℕ, z = ρ y ^ n}))
    rintro _ ⟨n, rfl⟩
    exact ⟨n, map_pow ρ y n⟩
  obtain ⟨i, hi⟩ := gen a hs
  obtain ⟨j, hj⟩ := sub hb
  exact ⟨i, j, by rw [ab, map_mul, hi, hj]⟩

theorem quadratic_frobenius : Statements.QuadraticFrobenius := by
  intro F L _ _ _ _ _ p P odd prime lies D x y hx mx hy χ cχ hχ ram
  obtain ⟨g, hg, ng⟩ := ram
  have one := inertia_values odd prime lies x hx mx χ cχ (fun a b _ => hχ a b) g hg ng
  refine ⟨one, ?_⟩
  by_cases z : χ y = 0
  · exact ⟨y, Or.inl rfl, z, hy⟩
  have e : χ y = 1 := (binary_eq _ _).mpr (iff_of_false z one_ne_zero)
  refine ⟨x * y, Or.inr rfl, by rw [hχ, one, e]; decide, fun a => ?_⟩
  simpa only [Subgroup.coe_mul, mul_smul, sub_add_sub_cancel] using
    P.add_mem (Ideal.mem_inertia.mp hx (y.val • a)) (hy a)

end B0198.RamifiedCharacters
