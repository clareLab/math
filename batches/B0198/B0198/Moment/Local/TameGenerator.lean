module

public import B0198.Moment.Local.Conditions
public import B0198.RamifiedCharacters.Arithmetic.InertiaCocycles
public import B0198.RamifiedCharacters.Arithmetic.UnramifiedLocalCondition
import Mathlib.Algebra.GroupWithZero.Action.Units
import Mathlib.Algebra.Group.Subgroup.Actions
import Mathlib.Algebra.GroupWithZero.Action.End

public section

namespace B0198.Moment.Local

open B0198.Arithmetic B0198.Twists NumberField B0198.RamifiedCharacters

theorem continuous_smul_of_isOpen_stabilizer {G M : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MulAction G M] [TopologicalSpace M] [DiscreteTopology M] (x : M)
    (stab : IsOpen (MulAction.stabilizer G x : Set G)) : Continuous fun g : G => g • x := by
  apply continuous_discrete_rng.mpr
  intro y
  by_cases h : ∃ g₀ : G, g₀ • x = y
  · obtain ⟨g₀, rfl⟩ := h
    have e : (fun g : G => g • x) ⁻¹' {g₀ • x} =
        (fun g => g₀⁻¹ * g) ⁻¹' (MulAction.stabilizer G x : Set G) := by
      ext g
      simp only [Set.mem_preimage, Set.mem_singleton_iff, SetLike.mem_coe,
        MulAction.mem_stabilizer_iff, mul_smul]
      constructor
      · intro hg
        rw [hg, inv_smul_smul]
      · intro hg
        exact (eq_inv_smul_iff.mp hg.symm).symm
    rw [e]
    exact stab.preimage (continuous_const.mul continuous_id)
  · have e : (fun g : G => g • x) ⁻¹' {y} = ∅ := by
      ext g
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      exact fun hg => h ⟨g, hg⟩
    rw [e]
    exact isOpen_empty

theorem tame_generator_vanishing : TameGeneratorVanishing := by
  intro F L _ _ _ _ _ p odd τ hτ moves M _ _ _ hM stab two z zc zcr zτ
  let _ : TopologicalSpace M := ⊥
  have : DiscreteTopology M := ⟨rfl⟩
  have cont : ∀ x : M, Continuous fun g : Gal(L/F) => g • x :=
    fun x => continuous_smul_of_isOpen_stabilizer x (stab x)
  have over := primeAbove_spec (L := L) p
  let I := (B0198.Twists.primeAbove L p).inertia Gal(L/F)
  let π : I →* (AddMonoid.End M)ˣ :=
    ((DistribMulAction.toAddMonoidEnd Gal(L/F) M).toHomUnits).comp I.subtype
  let Q := π.range
  let π' : I →* Q := π.rangeRestrict
  have : Finite (AddMonoid.End M) :=
    Finite.of_injective (fun f : AddMonoid.End M => (f : M → M)) DFunLike.coe_injective
  have : Finite (AddMonoid.End M)ˣ :=
    Finite.of_injective (fun u : (AddMonoid.End M)ˣ => (u : AddMonoid.End M))
      fun _ _ h => Units.ext h
  let _ : TopologicalSpace Q := ⊥
  have : DiscreteTopology Q := ⟨rfl⟩
  have hπ' : Continuous π' := by
    apply continuous_discrete_rng.mpr
    intro q
    have e : π' ⁻¹' {q} =
        ⋂ x : M, (fun g : I => g.1 • x) ⁻¹' {((q : (AddMonoid.End M)ˣ) : AddMonoid.End M) x} := by
      ext g
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter]
      constructor
      · rintro rfl x
        rfl
      · intro h
        apply Subtype.ext
        apply Units.ext
        apply AddMonoidHom.ext
        intro x
        exact h x
    rw [e]
    exact isOpen_iInter_of_finite fun x =>
      (isOpen_discrete _).preimage ((cont x).comp continuous_subtype_val)
  have hQ : IsPGroup 2 Q := by
    rintro ⟨_, g, rfl⟩
    obtain ⟨k, hk⟩ := two g.1 g.2
    refine ⟨k, Subtype.ext (Units.ext (AddMonoidHom.ext fun x => ?_))⟩
    change (((π g ^ 2 ^ k : (AddMonoid.End M)ˣ) : AddMonoid.End M)) x = x
    rw [← map_pow]
    exact hk x
  have key := inertia_cocycles F L p (B0198.Twists.primeAbove L p) odd over.1 over.2 ⟨τ, hτ⟩
    moves Q M π' hπ' hQ hM (fun g => z g.1) (fun _ => 0)
    (zc.continuous.comp continuous_subtype_val) continuous_const (fun g h => zcr g.1 h.1)
    (fun g h => by simp) zτ
  have van : ∀ g ∈ I, z g = 0 := fun g hg => congrFun key ⟨g, hg⟩
  refine ⟨van, fun triv k g hg => ?_⟩
  have z1 : z 1 = 0 := by
    have h := zcr 1 1
    rwa [mul_one, one_smul, left_eq_add] at h
  rw [mul_assoc, zcr k (g * k⁻¹), zcr g k⁻¹, van g hg, zero_add, triv g hg, ← zcr k k⁻¹,
    mul_inv_cancel, z1]

end B0198.Moment.Local
