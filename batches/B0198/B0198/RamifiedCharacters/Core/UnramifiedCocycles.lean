module

public import B0198.RamifiedCharacters.Arithmetic.ReducedCocycleFiniteness
public import B0198.RamifiedCharacters.Core.CharacterExpansion
public import B0198.RamifiedCharacters.Core.DetectionModules
import Mathlib.FieldTheory.Galois.Profinite

public section

namespace B0198.Moment

open B0198.Arithmetic B0198.Twists NumberField B0198.RamifiedCharacters Topology Filter

theorem finite_unramified_cocycles {F L : Type} [Field F] [NumberField F] [Field L]
    [Algebra F L] [IsAlgClosure F L] {U : Type} [AddCommGroup U] [Module (ZMod 2) U] [Finite U]
    (act : Gal(L/F) → U →+ U) (h1 : ∀ x, act 1 x = x)
    (hmul : ∀ g h x, act (g * h) x = act g (act h x)) (N : Subgroup Gal(L/F))
    (hN : IsOpen (N : Set Gal(L/F))) (hNtriv : ∀ g ∈ N, ∀ x, act g x = x)
    (A : Finset (PrimeIdeal F))
    (hin : ∀ p, p ∉ A → ∀ g ∈ (primeAbove L p).inertia Gal(L/F), ∀ x, act g x = x) :
    {z : Gal(L/F) → U | IsLocallyConstant z ∧ (∀ g h, z (g * h) = z g + act g (z h)) ∧
      ∀ p, p ∉ A → ∀ g ∈ (primeAbove L p).inertia Gal(L/F), z g = 0}.Finite := by
  classical
  have two : ∀ t : ZMod (2 ^ 1), t + t = 0 := by decide
  let _ : TopologicalSpace Binary := ⊥
  have : DiscreteTopology Binary := ⟨rfl⟩
  let _ : TopologicalSpace (ZMod (2 ^ 1)) := ⊥
  have : DiscreteTopology (ZMod (2 ^ 1)) := ⟨rfl⟩
  have : Finite (U →+ ZMod 2) := finite_addMonoidHom
  let ev : U → (U →+ ZMod 2) → ZMod (2 ^ 1) := fun x l => l x
  let ρ : Gal(L/F) → ((U →+ ZMod 2) → ZMod (2 ^ 1)) →+ ((U →+ ZMod 2) → ZMod (2 ^ 1)) :=
    fun g => { toFun := fun f l => f (l.comp (act g)), map_zero' := rfl,
               map_add' := fun _ _ => rfl }
  have hev_add : ∀ x y, ev (x + y) = ev x + ev y := fun x y => funext fun l => map_add l x y
  have hev_act : ∀ g x, ev (act g x) = ρ g (ev x) := fun g x => rfl
  have hev_inj : Function.Injective ev := by
    intro x y e
    by_contra hne
    have hx : x - y ∉ (⊥ : AddSubgroup U) := by
      rw [AddSubgroup.mem_bot, sub_eq_zero]
      exact hne
    obtain ⟨l, -, hl⟩ := exists_functional_of_not_mem ⊥ (x - y) hx
    have e' : l x = l y := congrFun e l
    rw [map_sub, e', sub_self] at hl
    exact zero_ne_one hl
  let T := conjugates (absoluteInertia A (primeAbove L))
  have sub : (fun z => ev ∘ z) '' {z : Gal(L/F) → U | IsLocallyConstant z ∧
      (∀ g h, z (g * h) = z g + act g (z h)) ∧
      ∀ p, p ∉ A → ∀ g ∈ (primeAbove L p).inertia Gal(L/F), z g = 0} ⊆
      (binaryCocycles ρ T : Set (Gal(L/F) → (U →+ ZMod 2) → ZMod (2 ^ 1))) := by
    rintro _ ⟨z, ⟨hloc, hcoc, hz⟩, rfl⟩
    refine ⟨(hloc.comp ev).continuous, fun g h => ?_, fun g => ?_, ?_⟩
    · show ev (z (g * h)) = ev (z g) + ρ g (ev (z h))
      rw [hcoc, hev_add, hev_act]
    · funext l
      rw [Pi.smul_apply, Pi.zero_apply, two_nsmul]
      exact two _
    · rintro _ ⟨k, t, ⟨p, hp, ht⟩, rfl⟩
      have one : z 1 = 0 := by
        have h := hcoc 1 1
        rwa [mul_one, h1, left_eq_add] at h
      show ev (z (k * t * k⁻¹)) = 0
      rw [hcoc (k * t) k⁻¹, hcoc k t, hz p hp t ht, map_zero, add_zero, hmul,
        hin p hp t ht, ← hcoc k k⁻¹, mul_inv_cancel, one]
      funext l
      exact map_zero l
  have nhd : {g : Gal(L/F) | ∀ y, ρ g y = y} ∈ 𝓝 1 := by
    refine Filter.mem_of_superset (hN.mem_nhds N.one_mem) fun g hg y => ?_
    funext l
    show y (l.comp (act g)) = y l
    congr 1
    ext x
    exact congrArg l (hNtriv g hg x)
  obtain ⟨E, fin, hE⟩ := (krullTopology_mem_nhds_one_iff F L _).mp nhd
  have : NumberField E := NumberField.of_module_finite F E
  have : Finite (Gal(L/F) ⧸ E.fixingSubgroup) := by
    apply E.fixingSubgroup.index_ne_zero_iff_finite.mp
    rw [← E.finrank_eq_fixingSubgroup_index]
    exact Module.finrank_pos.ne'
  obtain ⟨S, -, reps⟩ := finite_transversal E.fixingSubgroup
  let Tq := (finite_primes_above (E := E) A).toFinset
  obtain ⟨Hfin, -⟩ := absolute_restriction F L E A (primeAbove L) Tq Tq subset_rfl
    (fun p => primeAbove_spec p)
    (fun p hp q hq => (finite_primes_above (E := E) A).mem_toFinset.mpr ⟨p, hp, hq⟩)
  obtain ⟨cfin, -⟩ := character_bound 1 ρ T E.fixingSubgroup S (fun k v => hE k.property v)
    reps Hfin
  exact Set.Finite.of_finite_image ((Set.toFinite _).subset sub)
    (Function.Injective.comp_left hev_inj).injOn

end B0198.Moment
