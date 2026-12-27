module

public import B0166.Frobenius.Main
public import Mathlib.Algebra.Group.WithOne.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Set.Card

@[expose] public section

noncomputable section

namespace B0166

open Module Finset

section Powers

variable {S : Type} [SemigroupWithZero S] [IsMulCommutative S]

omit [IsMulCommutative S] in
theorem coe_semigroupPower {n : ℕ} (hn : 1 ≤ n) (x : S) :
    ((semigroupPower n x : S) : WithOne S) = (x : WithOne S) ^ n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn'
    · rw [zero_add, pow_one]
      rfl
    · rw [semigroupPower, positivePower_succ _ hn', WithOne.coe_mul, ← semigroupPower, ih hn',
        pow_succ']

omit [IsMulCommutative S] in
theorem semigroupPower_mul_exponent {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (x : S) :
    semigroupPower (a * b) x = semigroupPower b (semigroupPower a x) := by
  apply WithOne.coe_injective
  rw [coe_semigroupPower (Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (by omega) (by omega))),
    coe_semigroupPower hb, coe_semigroupPower ha, pow_mul]

theorem semigroupPower_mul_distrib {n : ℕ} (hn : 1 ≤ n) (x y : S) :
    semigroupPower n (x * y) = semigroupPower n x * semigroupPower n y := by
  apply WithOne.coe_injective
  have hc : Commute (x : WithOne S) (y : WithOne S) := by
    show (x : WithOne S) * y = y * x
    rw [← WithOne.coe_mul, ← WithOne.coe_mul, mul_comm']
  rw [coe_semigroupPower hn, WithOne.coe_mul, WithOne.coe_mul, coe_semigroupPower hn,
    coe_semigroupPower hn, hc.mul_pow]

variable (S) in
abbrev PowerElements (m : ℕ) : Type := {s : S // ∃ x : S, semigroupPower m x = s}

@[instance_reducible]
def powerElementsSemigroup {m : ℕ} (hm : 1 ≤ m) : SemigroupWithZero (PowerElements S m) where
  mul a b := ⟨a.1 * b.1, by
    obtain ⟨x, hx⟩ := a.2
    obtain ⟨y, hy⟩ := b.2
    exact ⟨x * y, by rw [semigroupPower_mul_distrib hm, hx, hy]⟩⟩
  mul_assoc a b c := Subtype.ext (mul_assoc a.1 b.1 c.1)
  zero := ⟨0, ⟨0, semigroupPower_zero hm⟩⟩
  zero_mul a := Subtype.ext (zero_mul a.1)
  mul_zero a := Subtype.ext (mul_zero a.1)

end Powers

theorem prime_power_count (S : Type) [SemigroupWithZero S] [IsMulCommutative S] [Finite S]
    (hnil : IsNilpotentProduct (fun x y : S => x * y)) (p : ℕ) (hp : p.Prime) :
    p * {y : S | y ≠ 0 ∧ ∃ x : S, semigroupPower p x = y}.ncard ≤ {x : S | x ≠ 0}.ncard := by
  classical
  have := Fact.mk hp
  have : Fintype {s : S // s ≠ 0} := Fintype.ofFinite _
  have hμ := contractedProduct_commAssoc (K := ZMod p) (S := S)
  have hnilA := contracted_nilpotent (K := ZMod p) hnil
  have h1 := frobeniusSpanBound (ZMod p) p hp 1 (ContractedSemigroupAlgebra (ZMod p) S)
    (contractedProduct (ZMod p) S) hμ hnilA
  rw [pow_one, contracted_finrank] at h1
  let T : Set {s : S // s ≠ 0} := {t | ∃ x : S, semigroupPower p x = t.val}
  have hspan := powerSpan_eq_span_basis (contractedProduct (ZMod p) S) hμ p 1
    (Finsupp.basisSingleOne (R := ZMod p) (ι := {s : S // s ≠ 0}))
  rw [pow_one] at hspan
  have hgen : (Set.range fun s : {s : S // s ≠ 0} => power (contractedProduct (ZMod p) S) p
      ((Finsupp.basisSingleOne (R := ZMod p) (ι := {s : S // s ≠ 0})) s)) ⊆
        Set.range (fun t : T => contractedOf (ZMod p) (t.val.val)) ∪ {0} := by
    rintro _ ⟨s, rfl⟩
    rw [Finsupp.coe_basisSingleOne]
    beta_reduce
    rw [← contractedOf_val, ← contractedOf_power]
    by_cases h0 : semigroupPower p s.val = 0
    · right
      rw [h0, contractedOf_zero]
      rfl
    · left
      exact ⟨⟨⟨_, h0⟩, s.val, rfl⟩, rfl⟩
  have hgen' : Set.range (fun t : T => contractedOf (ZMod p) (t.val.val)) ⊆
      Set.range fun s : {s : S // s ≠ 0} => power (contractedProduct (ZMod p) S) p
        ((Finsupp.basisSingleOne (R := ZMod p) (ι := {s : S // s ≠ 0})) s) := by
    rintro _ ⟨⟨t, x, hx⟩, rfl⟩
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact t.2 (by rw [← hx, semigroupPower_zero (Nat.one_le_iff_ne_zero.mpr hp.ne_zero)])
    refine ⟨⟨x, hx0⟩, ?_⟩
    rw [Finsupp.coe_basisSingleOne]
    beta_reduce
    rw [← contractedOf_val, ← contractedOf_power, hx]
  have hspanT : powerSpan (contractedProduct (ZMod p) S) p =
      Submodule.span (ZMod p) (Set.range fun t : T => contractedOf (ZMod p) (t.val.val)) := by
    rw [hspan]
    apply le_antisymm
    · refine (Submodule.span_mono hgen).trans ?_
      rw [Submodule.span_union, Submodule.span_singleton_eq_bot.mpr rfl, sup_bot_eq]
    · exact Submodule.span_mono hgen'
  have hli : LinearIndependent (ZMod p) (fun t : T => contractedOf (ZMod p) (t.val.val)) := by
    have := (Finsupp.basisSingleOne (R := ZMod p) (ι := {s : S // s ≠ 0})).linearIndependent.comp
      (fun t : T => t.val) Subtype.val_injective
    convert this using 1
    funext t
    simp [contractedOf_val]
  have : Fintype T := Fintype.ofFinite _
  rw [hspanT, finrank_span_eq_card hli] at h1
  have hP : {y : S | y ≠ 0 ∧ ∃ x : S, semigroupPower p x = y} =
      (fun t : {s : S // s ≠ 0} => t.val) '' T := by
    ext y
    constructor
    · rintro ⟨hy0, hx⟩
      exact ⟨⟨y, hy0⟩, hx, rfl⟩
    · rintro ⟨t, hx, rfl⟩
      exact ⟨t.2, hx⟩
  rw [hP, Set.ncard_image_of_injective _ Subtype.val_injective, ← Nat.card_coe_set_eq T,
    Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
  exact h1

theorem semigroupPowerCount :
    ∀ (S : Type) [SemigroupWithZero S] [IsMulCommutative S] [Finite S],
      IsNilpotentProduct (fun x y : S => x * y) →
      ∀ n : ℕ, 0 < n →
        n * {y : S | y ≠ 0 ∧ ∃ x : S, semigroupPower n x = y}.ncard ≤ {x : S | x ≠ 0}.ncard := by
  intro S _ _ _ hnil n hn
  induction n using Nat.strong_induction_on generalizing S with
  | _ n ih =>
  rcases Nat.lt_or_ge n 2 with hlt | hge
  · have h1 : n = 1 := by omega
    subst h1
    rw [one_mul]
    refine Set.ncard_le_ncard (fun y hy => hy.1) (Set.toFinite _)
  have hp := Nat.minFac_prime (by omega : n ≠ 1)
  obtain ⟨n', hn'⟩ := Nat.minFac_dvd n
  set p := n.minFac
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hn'1 : 1 ≤ n' := by
    rcases Nat.eq_zero_or_pos n' with h | h
    · rw [h, Nat.mul_zero] at hn'
      omega
    · exact h
  have hn'lt : n' < n := by
    rw [hn']
    have := hp.two_le
    nlinarith
  have hP := prime_power_count S hnil p hp
  let : SemigroupWithZero (PowerElements S p) := powerElementsSemigroup hp1
  have hval : ∀ a b : PowerElements S p, (a * b).1 = a.1 * b.1 := fun _ _ => rfl
  have hval0 : (0 : PowerElements S p).1 = 0 := rfl
  have : IsMulCommutative (PowerElements S p) :=
    isMulCommutative_iff.mpr fun a b => Subtype.ext (by rw [hval, hval, mul_comm'])
  have : Finite (PowerElements S p) := Subtype.finite
  have hnil' : IsNilpotentProduct (fun x y : PowerElements S p => x * y) := by
    obtain ⟨k, hk⟩ := hnil
    exact ⟨k, productsVanish_of_injective _ _ (fun a : PowerElements S p => a.1) hval hval0
      Subtype.val_injective hk⟩
  have hIH := ih n' hn'lt (PowerElements S p) hnil' (by omega)
  have hpowval : ∀ (k : ℕ) (a : PowerElements S p), (semigroupPower k a).1 = semigroupPower k a.1 :=
    fun k a => positivePower_map _ _ (fun a : PowerElements S p => a.1) hval k a
  have e1 : {x : PowerElements S p | x ≠ 0}.ncard =
      {y : S | y ≠ 0 ∧ ∃ x : S, semigroupPower p x = y}.ncard := by
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
    congr 1
    ext y
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨fun h => ha (Subtype.ext (h.trans hval0.symm)), a.2⟩
    · rintro ⟨hy0, hx⟩
      exact ⟨⟨y, hx⟩, fun h => hy0 (congrArg Subtype.val h), rfl⟩
  have e2 : {y : PowerElements S p | y ≠ 0 ∧ ∃ x, semigroupPower n' x = y}.ncard =
      {y : S | y ≠ 0 ∧ ∃ x : S, semigroupPower n x = y}.ncard := by
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
    congr 1
    ext y
    constructor
    · rintro ⟨a, ⟨ha, x, hx⟩, rfl⟩
      refine ⟨fun h => ha (Subtype.ext (h.trans hval0.symm)), ?_⟩
      obtain ⟨z, hz⟩ := x.2
      refine ⟨z, ?_⟩
      rw [hn', semigroupPower_mul_exponent hp1 hn'1, hz, ← hpowval, hx]
    · rintro ⟨hy0, z, hz⟩
      have hy : ∃ x, semigroupPower p x = y := ⟨semigroupPower n' z, by
        rw [← semigroupPower_mul_exponent hn'1 hp1, mul_comm, ← hn', hz]⟩
      refine ⟨⟨y, hy⟩, ⟨fun h => hy0 (congrArg Subtype.val h),
        ⟨semigroupPower p z, z, rfl⟩, Subtype.ext ?_⟩, rfl⟩
      rw [hpowval, ← semigroupPower_mul_exponent hp1 hn'1, ← hn']
      exact hz
  rw [e1, e2] at hIH
  calc n * {y : S | y ≠ 0 ∧ ∃ x : S, semigroupPower n x = y}.ncard =
      p * (n' * {y : S | y ≠ 0 ∧ ∃ x : S, semigroupPower n x = y}.ncard) := by
        rw [← mul_assoc, ← hn']
    _ ≤ p * {y : S | y ≠ 0 ∧ ∃ x : S, semigroupPower p x = y}.ncard :=
        Nat.mul_le_mul_left _ hIH
    _ ≤ {x : S | x ≠ 0}.ncard := hP

end B0166
