module

public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Algebra.Group.TypeTags.Hom
public import Mathlib.Data.ZMod.Basic

@[expose] public noncomputable section

namespace B0194

open Multiplicative

variable {p : ℕ} [hp : Fact p.Prime]

theorem card_cyclic (m : ℕ) [NeZero m] : Nat.card (Multiplicative (ZMod m)) = m := by
  rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]

theorem exists_prime_quotient {Q : Type*} [Group Q] [Finite Q] [Nontrivial Q]
    (hQ : IsPGroup p Q) :
    ∃ f : Q →* Multiplicative (ZMod p), Function.Surjective f := by
  have := hQ.isNilpotent
  have hd : p ∣ Nat.card Q :=
    hQ.card_eq_or_dvd.resolve_left (ne_of_gt Finite.one_lt_card)
  obtain ⟨N, hn, hN⟩ := Group.IsNilpotent.exists_normal_index_eq_of_dvd_card hd
  rw [Subgroup.index_eq_card] at hn
  let e := mulEquivOfPrimeCardEq hn (card_cyclic p)
  exact ⟨e.toMonoidHom.comp (QuotientGroup.mk' N),
    e.surjective.comp (QuotientGroup.mk'_surjective N)⟩

def cyclicReduction {n : ℕ} (hn : 0 < n) :
    Multiplicative (ZMod (p ^ n)) →* Multiplicative (ZMod p) :=
  AddMonoidHom.toMultiplicative
    (ZMod.castHom (dvd_pow_self p hn.ne') (ZMod p)).toAddMonoidHom

omit hp in
theorem cyclicReduction_surjective {n : ℕ} (hn : 0 < n) :
    Function.Surjective (cyclicReduction (p := p) hn) := by
  intro y
  obtain ⟨x, hx⟩ := ZMod.castHom_surjective (dvd_pow_self p hn.ne') y.toAdd
  exact ⟨ofAdd x, congrArg ofAdd hx⟩

theorem surjective_of_cyclicReduction {H : Type*} [Group H] {n : ℕ} (hn : 0 < n)
    (g : H →* Multiplicative (ZMod (p ^ n)))
    (hs : Function.Surjective ((cyclicReduction hn).comp g)) :
    Function.Surjective g := by
  obtain ⟨x, hx⟩ := hs (ofAdd 1)
  let a := (g x).toAdd
  have hu : IsUnit a := by
    rw [← ZMod.natCast_zmod_val a, ZMod.isUnit_natCast_iff_not_dvd_pow hp.out hn]
    intro hd
    have hz : (a.val : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    let r := ZMod.castHom (dvd_pow_self p hn.ne') (ZMod p)
    have hr : r a = 1 := congrArg toAdd hx
    apply one_ne_zero (α := ZMod p)
    rw [← hr, ← ZMod.natCast_zmod_val a, map_natCast, hz]
  intro y
  let b := y.toAdd * a⁻¹
  refine ⟨x ^ b.val, ?_⟩
  apply toAdd.injective
  rw [map_pow, toAdd_pow, nsmul_eq_mul, ZMod.natCast_zmod_val]
  change y.toAdd * a⁻¹ * a = y.toAdd
  rw [mul_assoc, ZMod.inv_mul_of_unit a hu, mul_one]

end B0194
