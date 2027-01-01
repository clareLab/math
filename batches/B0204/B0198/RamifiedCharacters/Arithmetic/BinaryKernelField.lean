module

public import B0198.RamifiedCharacters.Arithmetic.CoefficientField
import Mathlib.Data.Fintype.Pi

public section

namespace B0198.RamifiedCharacters

open IntermediateField Multiplicative

theorem binary_kernel_field : Statements.BinaryKernelField := by
  classical
  intro F L _ _ _ _ _ _ _ K _ _ B _ c cont add conj
  let G := Gal(L/F)
  let H := K.fixingSubgroup
  have one : c 1 = 0 := by
    have e := add 1 H.one_mem 1 H.one_mem
    rwa [one_mul, left_eq_add] at e
  let J : Subgroup G :=
    { carrier := {g | g ∈ H ∧ c g = 0}
      one_mem' := ⟨H.one_mem, one⟩
      mul_mem' := by
        rintro a b ⟨ha, ea⟩ ⟨hb, eb⟩
        exact ⟨H.mul_mem ha hb, by rw [add a ha b hb, ea, eb, add_zero]⟩
      inv_mem' := by
        rintro a ⟨ha, ea⟩
        have h := add a ha a⁻¹ (H.inv_mem ha)
        rw [mul_inv_cancel, one, ea, zero_add] at h
        exact ⟨H.inv_mem ha, h.symm⟩ }
  have normal : J.Normal := by
    constructor
    intro g hg a
    exact ⟨Subgroup.Normal.conj_mem g (show g ∈ H from hg.1) a, conj g hg.1 hg.2 a⟩
  have op : IsOpen (J : Set G) :=
    (fixingSubgroup_isOpen K).inter ((isOpen_discrete {0}).preimage cont)
  let D : ClosedSubgroup Gal(L/F) := ⟨J, J.isClosed_of_isOpen op⟩
  let E := fixedField J
  have eq : E.fixingSubgroup = J := InfiniteGalois.fixingSubgroup_fixedField D
  have sub : J ≤ H := fun _ h => h.1
  have finite : FiniteDimensional F E := by
    apply (InfiniteGalois.isOpen_iff_finite E).mp
    rw [eq]
    exact op
  have gal : IsGalois F E := by
    apply (InfiniteGalois.normal_iff_isGalois E).mp
    rw [eq]
    exact normal
  refine ⟨E, (le_fixedField_iff_le_fixingSubgroup J K).mpr sub, finite, gal,
    fun g => by rw [eq]; rfl, ?_⟩
  let W := B → Binary
  let π : H →* Multiplicative W :=
    { toFun := fun g => ofAdd (c g.val)
      map_one' := congrArg ofAdd one
      map_mul' := fun g h => congrArg ofAdd (add g.val g.property h.val h.property) }
  have ker : J.subgroupOf H = π.ker := by
    ext g
    change (g.val ∈ H ∧ c g.val = 0) ↔ c g.val = 0
    exact and_iff_right g.property
  have hp : IsPGroup 2 (Multiplicative W) := by
    intro w
    refine ⟨1, ?_⟩
    rw [pow_one, sq]
    exact congrArg ofAdd (binary_sum w.toAdd)
  obtain ⟨r, hr⟩ := IsPGroup.iff_card.mp (hp.to_subgroup π.range)
  refine ⟨r, ?_, ?_⟩
  · have size : Nat.card (Multiplicative W) = 2 ^ Nat.card B := by
      rw [Nat.card_congr (toAdd : Multiplicative W ≃ W)]
      have hb : Nat.card Binary = 2 := by rw [Nat.card_eq_fintype_card, ZMod.card]
      unfold W
      rw [Nat.card_fun, hb]
    have h := Nat.card_le_card_of_injective (fun a : π.range => a.val)
      Subtype.val_injective
    rw [hr, size] at h
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h
  rw [E.finrank_eq_fixingSubgroup_index, K.finrank_eq_fixingSubgroup_index, eq,
    ← Subgroup.relIndex_mul_index sub]
  have rel : J.relIndex H = 2 ^ r := by
    change (J.subgroupOf H).index = _
    rw [ker, Subgroup.index_ker, hr]
  rw [rel]

end B0198.RamifiedCharacters
