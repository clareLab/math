module

public import B0192.GraphRing.CharacterKernel
public import Mathlib.Data.ZMod.Basic

@[expose] public section

namespace B0192

universe u

variable {G : Type u} [Group G]

theorem exists_surjective_same_kernel (χ : G →* Multiplicative ℤ) (g : G) (hg : χ g ≠ 1) :
    ∃ α : G →* Multiplicative ℤ, Function.Surjective α ∧ ∀ x, χ x = 1 ↔ α x = 1 := by
  have hn : Nontrivial χ.range :=
    ⟨χ.rangeRestrict g, 1, fun h => hg (congrArg Subtype.val h)⟩
  let e : χ.range ≃* Multiplicative ℤ := intCyclicMulEquiv.symm
  refine ⟨e.toMonoidHom.comp χ.rangeRestrict, e.surjective.comp χ.rangeRestrict_surjective,
    fun x => ?_⟩
  change χ x = 1 ↔ e (χ.rangeRestrict x) = 1
  conv_rhs => rw [← map_one e, e.injective.eq_iff]
  exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

theorem finiteIndex_separates_kernel (χ : G →* Multiplicative ℤ) (x : G) (hx : χ x ≠ 1) :
    ∃ P : Subgroup G, P.FiniteIndex ∧ χ.ker ≤ P ∧ x ∉ P := by
  let k := Multiplicative.toAdd (χ x)
  have hk : k ≠ 0 := fun h => hx (by exact congrArg Multiplicative.ofAdd h)
  let n := k.natAbs + 1
  have hn : NeZero n := ⟨Nat.succ_ne_zero _⟩
  let f : Multiplicative ℤ →* Multiplicative (ZMod n) :=
    MonoidHom.mk' (fun y => Multiplicative.ofAdd ((Multiplicative.toAdd y : ℤ) : ZMod n))
      (fun a b => by rw [toAdd_mul, Int.cast_add, ofAdd_add])
  have : Finite (Multiplicative (ZMod n)) := inferInstanceAs (Finite (ZMod n))
  have hfin : Finite (f.comp χ).range :=
    Finite.of_injective _ (f.comp χ).range.subtype_injective
  refine ⟨(f.comp χ).ker, inferInstance, fun y hy => ?_, fun h => ?_⟩
  · rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.mem_ker.mp hy, map_one]
  · have he : (k : ZMod n) = 0 := ofAdd_eq_one.mp (show f (χ x) = 1 from h)
    have hd := Int.natAbs_le_of_dvd_ne_zero ((CharP.intCast_eq_zero_iff (ZMod n) n k).mp he) hk
    rw [Int.natAbs_natCast] at hd
    exact Nat.not_succ_le_self _ hd

theorem separable_kernel_of_finiteIndex {V : Subgroup G} [V.FiniteIndex]
    (χ : V →* Multiplicative ℤ) (x : G) (hx : x ∉ kernelSubgroup χ) :
    ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧ x ∉ kernelSubgroup χ ⊔ N := by
  by_cases hv : x ∈ V
  · obtain ⟨P, hp, hk, hn⟩ := finiteIndex_separates_kernel χ ⟨x, hv⟩
      (fun h => hx (mem_kernelSubgroup.2 ⟨hv, h⟩))
    let Q := P.map V.subtype
    have hq : Q.FiniteIndex := by
      refine ⟨?_⟩
      rw [Subgroup.index_map_subtype]
      exact mul_ne_zero hp.index_ne_zero V.index_ne_zero_of_finite
    have hle : kernelSubgroup χ ⊔ Q.normalCore ≤ Q :=
      sup_le (Subgroup.map_mono hk) Q.normalCore_le
    refine ⟨Q.normalCore, inferInstance, inferInstance, fun h => ?_⟩
    obtain ⟨y, hy, he⟩ := hle h
    exact hn ((show y = ⟨x, hv⟩ from Subtype.ext he) ▸ hy)
  · exact ⟨V.normalCore, inferInstance, inferInstance,
      fun h => hv (sup_le (kernelSubgroup_le χ) V.normalCore_le h)⟩

end B0192
