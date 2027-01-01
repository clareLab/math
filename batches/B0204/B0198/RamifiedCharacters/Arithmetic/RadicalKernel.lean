module

public import B0198.RamifiedCharacters.Arithmetic.DecompositionByFrobenius
public import B0198.RamifiedCharacters.Arithmetic.OddInertiaQuotients
public import B0198.RamifiedCharacters.Arithmetic.FrobeniusOnRadicals
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.Topology.LocallyConstant.Basic

public section

namespace B0198.RamifiedCharacters

open B0198.Arithmetic NumberField
open scoped Pointwise

variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
  (P : Ideal (𝓞 L)) (u : Fˣ)

local notation "D" => MulAction.stabilizer Gal(L/F) P

omit [NumberField F] in
theorem inertia_closed : IsClosed (P.inertia D : Set D) := by
  have eq : (P.inertia D : Set D) =
      ⋂ x : 𝓞 L, (D).subtype ⁻¹' {g : Gal(L/F) | g • x - x ∈ P} := by
    ext g
    rw [Set.mem_iInter]
    exact Ideal.mem_inertia
  rw [eq]
  exact isClosed_iInter fun x =>
    (integral_orbit_closed (F := F) x {y | y - x ∈ P}).preimage continuous_subtype_val

@[expose] def radicalKernel : Subgroup D where
  carrier := {g | g ∈ P.inertia D ∧ ∀ n : ℕ, ∀ z : L,
    z ^ (2 ^ n) = algebraMap F L u.val → g.val z = z}
  one_mem' := ⟨Subgroup.one_mem _, fun _ _ _ => rfl⟩
  mul_mem' := by
    rintro g h ⟨a, b⟩ ⟨c, d⟩
    exact ⟨(P.inertia D).mul_mem a c, fun n z hz =>
      (congrArg g.val (d n z hz)).trans (b n z hz)⟩
  inv_mem' := by
    rintro g ⟨a, b⟩
    refine ⟨(P.inertia D).inv_mem a, fun n z hz => ?_⟩
    change g.val.symm z = z
    exact g.val.symm_apply_eq.mpr (b n z hz).symm

instance radicalKernel_normal : (radicalKernel P u).Normal where
  conj_mem := by
    rintro a ⟨h, fix⟩ b
    refine ⟨Subgroup.Normal.conj_mem a h b, ?_⟩
    intro n z hz
    change b.val (a.val (b.val⁻¹ z)) = z
    rw [fix n _ (radical_image hz b.val⁻¹)]
    exact b.val.apply_symm_apply _

omit [NumberField F] in
theorem radicalKernel_closed : IsClosed (radicalKernel P u : Set D) := by
  have eq : (radicalKernel P u : Set D) = (P.inertia D : Set D) ∩
      ⋂ n : ℕ, ⋂ z : L, ⋂ (_ : z ^ (2 ^ n) = algebraMap F L u.val),
        (D).subtype ⁻¹' (MulAction.stabilizer Gal(L/F) z : Set Gal(L/F)) := by
    ext g
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, SetLike.mem_coe,
      MulAction.mem_stabilizer_iff]
    rfl
  rw [eq]
  exact (inertia_closed P).inter (isClosed_iInter fun _ => isClosed_iInter fun z =>
    isClosed_iInter fun _ => (Subgroup.isClosed_of_isOpen _
      (stabilizer_isOpen_of_isIntegral z)).preimage continuous_subtype_val)

theorem radicalKernel_odd (p : PrimeIdeal F) (odd : (2 : 𝓞 F) ∉ p.asIdeal)
    (prime : P.IsPrime) (lies : P.LiesOver p.asIdeal) (hu : ord p u ≠ 0) :
    oddFiniteQuotients (radicalKernel P u) := by
  let N := radicalKernel P u
  let H := N.map (D).subtype
  have sub : H ≤ P.inertia Gal(L/F) := by
    rintro _ ⟨g, hg, rfl⟩
    exact hg.1
  have roots : ∀ g ∈ H, ∀ n : ℕ, ∃ y : L, y ^ (2 ^ n) = algebraMap F L u.val ∧ g y = y := by
    rintro _ ⟨g, hg, rfl⟩ n
    have : IsAlgClosed L := IsAlgClosure.isAlgClosed F
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F L u.val)
      (by positivity : 0 < 2 ^ n)
    exact ⟨y, hy, hg.2 n y hy⟩
  let e := N.equivMapOfInjective (D).subtype Subtype.val_injective
  have ce : Continuous e.symm := by
    refine continuous_induced_rng.mpr (continuous_induced_rng.mpr ?_)
    have eq : (Subtype.val ∘ (Subtype.val ∘ e.symm)) = (Subtype.val : H → Gal(L/F)) :=
      funext fun a => congrArg Subtype.val (e.apply_symm_apply a)
    rw [eq]
    exact continuous_subtype_val
  intro Q _ _ f cf sf
  exact odd_inertia_quotients F L p P odd prime lies u hu H sub roots Q
    (f.comp e.symm.toMonoidHom) (cf.comp_continuous ce) (sf.comp e.symm.surjective)

end B0198.RamifiedCharacters
