module

public import B0181.Representation.IndependentExtensions
public import B0181.Representation.AlgebraicSum
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

open B0178

namespace B0181

variable {α β K L : Type} [Field K] [Field L] {M : Matroid α} {N : Matroid β}

theorem IsAlgebraicOver.extendScalars (h : IsAlgebraicOver M K) (L : Type) [Field L]
    [Algebra K L] : IsAlgebraicOver M L := by
  obtain ⟨H, _, _, x, hx⟩ := h
  obtain ⟨Ω, _, _, _, _, _, _, hΩ⟩ := exists_independent_extensions K H L
  exact ⟨Ω, inferInstance, inferInstance, algebraMap H Ω ∘ x,
    fun I => (hx I).trans (hΩ I (fun i => x i))⟩

theorem IsAlgebraicOver.sum (hM : IsAlgebraicOver M K) (hN : IsAlgebraicOver N K) :
    IsAlgebraicOver (M.sum N) K := by
  obtain ⟨H, _, _, x, hx⟩ := hM
  obtain ⟨F, _, _, y, hy⟩ := hN
  obtain ⟨Ω, _, _, _, _, _, _, hΩ⟩ := exists_independent_extensions K H F
  let v : α ⊕ β → Ω := Sum.elim (algebraMap H Ω ∘ x) (algebraMap F Ω ∘ y)
  refine ⟨Ω, inferInstance, inferInstance, v, fun I => ?_⟩
  let S := (Sum.inl ⁻¹' I : Set α)
  let T := (Sum.inr ⁻¹' I : Set β)
  rw [Matroid.sum_indep_iff, hx, hy]
  constructor
  · rintro ⟨h₁, h₂⟩
    let e : I → S ⊕ T := fun i => match i with
      | ⟨.inl a, h⟩ => .inl ⟨a, h⟩
      | ⟨.inr b, h⟩ => .inr ⟨b, h⟩
    have he : Function.Injective e := by
      rintro ⟨a | b, h⟩ ⟨a' | b', h'⟩ <;> simp [e]
    have H₁ := (hΩ S (fun i => x i)).mp h₁
    have H₂ := (h₂.sumElim_comp H₁).comp e he
    convert H₂ using 1
    funext i
    rcases i with ⟨a | b, h⟩ <;> rfl
  · intro h
    let e : S → I := fun i => ⟨.inl i.val, i.property⟩
    let f : T → I := fun i => ⟨.inr i.val, i.property⟩
    have he : Function.Injective e := fun _ _ H =>
      Subtype.ext (Sum.inl_injective (congrArg Subtype.val H))
    have hf : Function.Injective f := fun _ _ H =>
      Subtype.ext (Sum.inr_injective (congrArg Subtype.val H))
    exact ⟨AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom K H Ω) (h.comp e he),
      AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom K F Ω) (h.comp f hf)⟩

theorem algebraicCharacteristicSet_sum (M : Matroid α) (N : Matroid β) :
    algebraicCharacteristicSet (M.sum N) =
      algebraicCharacteristicSet M ∩ algebraicCharacteristicSet N := by
  apply Set.Subset.antisymm (algebraicCharacteristicSet_sum_subset M N)
  rintro p ⟨⟨F, _, hf, hM⟩, ⟨H, _, hh, hN⟩⟩
  have he (k : Type) [Field k] [Algebra k F] [Algebra k H] :
      p ∈ algebraicCharacteristicSet (M.sum N) := by
    obtain ⟨Ω, _, _, _, _, _, _, -⟩ := exists_independent_extensions k F H
    have : CharP F p := hf ▸ ringChar.charP F
    have : CharP Ω p := charP_of_injective_algebraMap (algebraMap F Ω).injective p
    exact ⟨Ω, inferInstance, ringChar.eq Ω p,
      IsAlgebraicOver.sum (IsAlgebraicOver.extendScalars hM Ω)
        (IsAlgebraicOver.extendScalars hN Ω)⟩
  rcases ringChar_mem_insert_zero_primes F with h | h
  · have : CharP F 0 := h ▸ ringChar.charP F
    have h' : ringChar H = 0 := hh.trans (hf.symm.trans h)
    have : CharP H 0 := h' ▸ ringChar.charP H
    have : CharZero F := CharP.charP_to_charZero F
    have : CharZero H := CharP.charP_to_charZero H
    exact he ℚ
  · have : Fact p.Prime := ⟨hf ▸ h⟩
    have : CharP F p := hf ▸ ringChar.charP F
    have : CharP H p := hh ▸ ringChar.charP H
    let := ZMod.algebra F p
    let := ZMod.algebra H p
    exact he (ZMod p)

end B0181
