module

public import B0198.Cohomology.HilbertNorm
import Mathlib.Tactic.NormNum

public section

namespace B0198.Cohomology

open NumberField IsDedekindDomain ClassFieldTheory

theorem binary_product_even {K I : Type} [Field K] [CharZero K]
    (f : I → rootsOfUnity 2 K) (hf : Function.HasFiniteMulSupport f)
    (hp : ∏ᶠ i, f i = 1) : Even (Function.mulSupport f).ncard := by
  classical
  let z : rootsOfUnity 2 K := ⟨-1, by change (-1 : Kˣ) ^ 2 = 1; simp⟩
  have eq (i : I) (hi : i ∈ hf.toFinset) : f i = z := by
    have e : (f i).val.val ^ 2 = 1 := by
      rw [← Units.val_pow_eq_pow_val, show (f i).val ^ 2 = 1 from (f i).property]
      rfl
    rcases sq_eq_one_iff.mp e with h | h
    · exact (hf.mem_toFinset.mp hi (Subtype.ext (Units.ext h))).elim
    · exact Subtype.ext (Units.ext h)
  rw [finprod_eq_prod f hf, Finset.prod_congr rfl eq, Finset.prod_const] at hp
  have e : (-1 : K) ^ hf.toFinset.card = 1 := by
    have h : (-1 : Kˣ) ^ hf.toFinset.card = 1 := congrArg Subtype.val hp
    rw [← show (-1 : Kˣ).val = (-1 : K) from rfl, ← Units.val_pow_eq_pow_val, h]
    rfl
  rw [Set.ncard_eq_toFinset_card _ hf]
  exact (neg_one_pow_eq_one_iff_even (by norm_num : (-1 : K) ≠ 1)).mp e

theorem oddNormParity : Statements.OddNormParity := by
  intro K _ _ a b _ hs
  have hmu : (primitiveRoots 2 K).Nonempty :=
    ⟨-1, (mem_primitiveRoots (by decide : 0 < 2)).mpr (IsPrimitiveRoot.neg_one 0 (by decide))⟩
  obtain ⟨B, hB, hf, h⟩ := exists_globalHilbertPairingFamily_productFormula K 2 hmu
  let f (p : HeightOneSpectrum (𝓞 K)) :=
    GlobalHilbertPairingFamily.finiteFactor K B hmu p a b
  have inf (v : InfinitePlace K) : globalInfinitePlaceHilbertSymbol K 2 v a b = 1 := by
    apply infinite_factor_one
    by_contra hn
    exact (show False from hs (a := .inr v) hn)
  have prod := h a b
  simp only [inf, Finset.prod_const_one, one_mul] at prod
  have eq : normObstructions a b = Sum.inl '' Function.mulSupport f := by
    ext w
    cases w with
    | inl p =>
      have e : Sum.inl p ∈ normObstructions a b ↔ p ∈ Function.mulSupport f :=
        not_congr (finite_factor_iff B hB hmu a b p).symm
      rw [e]
      exact ⟨fun hp => ⟨p, hp, rfl⟩, fun ⟨q, hq, he⟩ => Sum.inl.inj he ▸ hq⟩
    | inr v =>
      constructor
      · intro hv
        exact (show False from hs hv).elim
      · rintro ⟨_, _, he⟩
        cases he
  rw [eq, Set.ncard_image_of_injective _ Sum.inl_injective]
  exact binary_product_even f (hf a b) prod

end B0198.Cohomology
