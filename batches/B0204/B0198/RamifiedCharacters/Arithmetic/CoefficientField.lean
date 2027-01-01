module

public import B0198.RamifiedCharacters.Arithmetic.DecompositionVanishing
import Mathlib.Data.Fintype.Pi

public section

namespace B0198.RamifiedCharacters

open IntermediateField Multiplicative

theorem coefficient_field : Statements.CoefficientField := by
  classical
  intro F L _ _ _ _ _ _ _ K _ _ I B _ _ s τ l S v f hf unit avoid
  let G := Gal(L/F)
  let H := K.fixingSubgroup
  have add (g : G) (hg : g ∈ H) (h : G) : f (g * h) = f g + f h := by
    funext t
    rw [Pi.add_apply]
    by_cases ht : t ⊆ s
    · rw [hf.2.2.1 _ _ _ ht, unit g hg, coefficient_translation_disjoint]
      exact fun i hi hit => avoid g hg i hi (ht hit)
    rw [hf.1 _ _ ht, hf.1 _ _ ht, hf.1 _ _ ht, add_zero]
  have one : f 1 = 0 := by
    have e := add 1 H.one_mem 1
    rwa [one_mul, left_eq_add] at e
  let J : Subgroup G :=
    { carrier := {g | g ∈ H ∧ f g = 0}
      one_mem' := ⟨H.one_mem, one⟩
      mul_mem' := by
        rintro a b ⟨ha, ea⟩ ⟨hb, eb⟩
        exact ⟨H.mul_mem ha hb, by rw [add a ha, ea, eb, add_zero]⟩
      inv_mem' := by
        rintro a ⟨ha, ea⟩
        have h := add a ha a⁻¹
        rw [mul_inv_cancel, one, ea, zero_add] at h
        exact ⟨H.inv_mem ha, h.symm⟩ }
  have normal : J.Normal := by
    constructor
    intro g hg a
    refine ⟨Subgroup.Normal.conj_mem g (show g ∈ H from hg.1) a, ?_⟩
    have e : f (g * a⁻¹) = f a⁻¹ := by rw [add g hg.1, hg.2, zero_add]
    funext t
    by_cases ht : t ⊆ s
    · rw [mul_assoc, hf.2.2.1 _ _ _ ht, e, ← hf.2.2.1 a a⁻¹ t ht,
        mul_inv_cancel, one]
    exact hf.1 _ _ ht
  let W := ↥s.powerset → B → Binary
  let c : G → W := fun g u => f g u.val
  have cont : Continuous c := continuous_pi fun u => hf.2.1 u.val
    (Finset.mem_powerset.mp u.property)
  have iff (g : G) : c g = 0 ↔ f g = 0 := by
    constructor
    · intro e
      funext t
      by_cases ht : t ⊆ s
      · exact congrFun e ⟨t, Finset.mem_powerset.mpr ht⟩
      exact hf.1 _ _ ht
    intro e
    funext u
    exact congrFun e u.val
  have op : IsOpen (J : Set G) := by
    have set : (J : Set G) = (H : Set G) ∩ c ⁻¹' {0} := by
      ext g
      exact and_congr_right fun _ => (iff g).symm
    rw [set]
    exact (fixingSubgroup_isOpen K).inter ((isOpen_discrete _).preimage cont)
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
  let π : H →* Multiplicative W :=
    { toFun := fun g => ofAdd (c g.val)
      map_one' := congrArg ofAdd ((iff _).mpr one)
      map_mul' := fun g h => congrArg ofAdd (funext fun u =>
        congrFun (add g.val g.property h.val) u.val) }
  have ker : J.subgroupOf H = π.ker := by
    ext g
    change (g.val ∈ H ∧ f g.val = 0) ↔ c g.val = 0
    rw [iff, and_iff_right g.property]
  have hp : IsPGroup 2 (Multiplicative W) := by
    intro w
    refine ⟨1, ?_⟩
    rw [pow_one, sq]
    exact congrArg ofAdd (binary_sum w.toAdd)
  obtain ⟨r, hr⟩ := IsPGroup.iff_card.mp (hp.to_subgroup π.range)
  refine ⟨r, ?_, ?_⟩
  · have size : Nat.card (Multiplicative W) = 2 ^ (Nat.card B * 2 ^ s.card) := by
      rw [Nat.card_congr (toAdd : Multiplicative W ≃ W)]
      have hb : Nat.card Binary = 2 := by rw [Nat.card_eq_fintype_card, ZMod.card]
      unfold W
      have hs : Nat.card ↥s.powerset = 2 ^ s.card := by
        rw [Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powerset]
      rw [Nat.card_fun, Nat.card_fun, hb, hs, pow_mul]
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
