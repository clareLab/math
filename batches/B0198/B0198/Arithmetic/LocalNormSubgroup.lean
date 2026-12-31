module

public import B0198.Arithmetic.ReciprocityOfNormRelation

@[expose] public section

namespace B0198.Arithmetic

open NumberField Finset
open scoped Classical

variable {K : Type*} [Field K] [NumberField K] (a b c : Kˣ)

theorem localNorm_one (v : Place K) : localNorm a 1 v :=
  localNorm_of_quadraticNorm a 1 ⟨1, 0, by simp⟩ v

theorem localNorm_mul (v : Place K) (hb : localNorm a b v) (hc : localNorm a c v) :
    localNorm a (b * c) v := by
  cases v with
  | inl p =>
    change quadraticNorm _ (algebraMap K (p.adicCompletion K) (b.val * c.val))
    rw [map_mul]
    exact quadraticNorm_mul hb hc
  | inr w =>
    change quadraticNorm _ (algebraMap K w.Completion (b.val * c.val))
    rw [map_mul]
    exact quadraticNorm_mul hb hc

theorem localNorm_inv (v : Place K) (hb : localNorm a b v) : localNorm a b⁻¹ v := by
  cases v with
  | inl p =>
    change quadraticNorm _ (algebraMap K (p.adicCompletion K) (b⁻¹).val)
    rw [Units.val_inv_eq_inv_val, map_inv₀]
    exact quadraticNorm_inv hb ((map_ne_zero _).mpr b.ne_zero)
  | inr w =>
    change quadraticNorm _ (algebraMap K w.Completion (b⁻¹).val)
    rw [Units.val_inv_eq_inv_val, map_inv₀]
    exact quadraticNorm_inv hb ((map_ne_zero _).mpr b.ne_zero)

def localNormSubgroup (a : Kˣ) (U : Finset (Place K)) : Subgroup Kˣ where
  carrier := {x | ∀ v ∈ U, localNorm a x v}
  one_mem' := fun v _ => localNorm_one a v
  mul_mem' := fun h k v hv => localNorm_mul _ _ _ _ (h v hv) (k v hv)
  inv_mem' := fun h v hv => localNorm_inv _ _ _ (h v hv)

noncomputable def localSquareClasses (S : Finset (PrimeIdeal K)) :
    Kˣ →* LocalClasses S := (localizationHom S).comp (QuotientGroup.mk' _)

theorem localSquareClasses_surjective (S : Finset (PrimeIdeal K)) :
    Function.Surjective (localSquareClasses S) := by
  intro x
  obtain ⟨y, rfl⟩ := surjectiveLocalization K S x
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
  exact ⟨b, rfl⟩

theorem localSquareClasses_ker (S : Finset (PrimeIdeal K)) :
    (localSquareClasses S).ker ≤ localNormSubgroup a (allPlaces S) := by
  intro x hx v hv
  apply localNorm_of_square_right
  change localize S (QuotientGroup.mk x) = 1 at hx
  cases v with
  | inl p =>
    have hp : p ∈ S := inl_mem_disjSum.mp hv
    have e := congrFun (congrArg Prod.fst hx) ⟨p, hp⟩
    change localClass (p.adicCompletion K) (QuotientGroup.mk x) = 1 at e
    rw [localClass_mk, squareClass_one_iff] at e
    exact not_not.mpr e
  | inr w =>
    have e := congrFun (congrArg Prod.snd hx) w
    change localClass w.Completion (QuotientGroup.mk x) = 1 at e
    rw [localClass_mk, squareClass_one_iff] at e
    exact not_not.mpr e

theorem localNormSubgroup_finiteIndex (S : Finset (PrimeIdeal K)) :
    (localNormSubgroup a (allPlaces S)).FiniteIndex := by
  have := finiteLocalClasses K S
  have hi : (localSquareClasses S).ker.FiniteIndex := by
    constructor
    rw [Subgroup.index_ker (G' := LocalClasses S) (localSquareClasses S)]
    exact Nat.card_pos.ne'
  exact Subgroup.finiteIndex_of_le (localSquareClasses_ker a S)

end B0198.Arithmetic
