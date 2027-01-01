module

public import B0198.RamifiedCharacters.Defs
public import B0198.Arithmetic.PowerClasses

public section

namespace B0198.RamifiedCharacters

open B0198.Arithmetic
open scoped Classical

theorem power_class_bound : Statements.PowerClassBound := by
  intro K _ _ n hn S T _
  let : NeZero n := ⟨hn.ne'⟩
  have : Finite (powerClasses K n T) := (finitePowerClasses K n hn T).to_subtype
  have : Finite (powerClasses K n S) := (finitePowerClasses K n hn S).to_subtype
  refine ⟨inferInstance, ?_⟩
  let A := powerClasses K n T
  let D := ↥(T \ S)
  choose x hx hv using fun a : A => a.property
  let f (a : A) (p : D) : ZMod n := ord p.val (x a)
  have pick (i : Set.range f) : ∃ a : A, f a = i.val := i.property
  choose b hb using pick
  let j (a : A) : Set.range f := ⟨f a, a, rfl⟩
  let r (a : A) := b (j a)
  have diff (a : A) : ∀ p : PrimeIdeal K, p ∉ S → (n : ℤ) ∣ ord p (x a / x (r a)) := by
    intro p hp
    have e : ord p (x a / x (r a)) = ord p (x a) - ord p (x (r a)) := by
      simp only [ord, map_div, toAdd_div]
      ring
    rw [e]
    by_cases h : p ∈ T
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
      exact (congrFun (hb (j a)) ⟨p, Finset.mem_sdiff.mpr ⟨h, hp⟩⟩).symm
    exact dvd_sub (hv a p h) (hv (r a) p h)
  let code (a : A) : (D → ZMod n) × powerClasses K n S :=
    (f a, ⟨QuotientGroup.mk (x a / x (r a)), _, rfl, diff a⟩)
  have inj : Function.Injective code := by
    intro a c h
    have e : j a = j c := Subtype.ext (congrArg Prod.fst h)
    have er : r a = r c := congrArg b e
    have hd := congrArg (fun t : (D → ZMod n) × powerClasses K n S => t.2.val) h
    change QuotientGroup.mk (x a / x (r a)) = QuotientGroup.mk (x c / x (r c)) at hd
    rw [er, QuotientGroup.mk_div, QuotientGroup.mk_div, div_left_inj, hx, hx] at hd
    exact Subtype.ext hd
  have hc : Nat.card (ZMod n) = n := by rw [Nat.card_eq_fintype_card, ZMod.card]
  have hd : Nat.card D = (T \ S).card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  have he := Nat.card_le_card_of_injective code inj
  rw [Nat.card_prod, Nat.card_fun, hc, hd] at he
  exact he

end B0198.RamifiedCharacters
