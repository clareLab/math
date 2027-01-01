module

public import B0198.RamifiedCharacters.Arithmetic.FrobeniusOnRadicals
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.FieldTheory.Finite.Basic

public section

namespace B0198.RamifiedCharacters

open B0198.Arithmetic NumberField

theorem two_power_period {q : ℕ} (hq : 1 < q) (odd : Odd q) (n k : ℕ)
    (per : q ^ k ≡ 1 [MOD 2 ^ (q ^ (2 ^ n) + 1)]) : 2 ^ n ∣ k := by
  let m := q ^ (2 ^ n)
  let N := 2 ^ (m + 1)
  have he := Nat.ModEq.pow_totient (odd.coprime_two_right.pow_right (m + 1))
  rw [Nat.totient_prime_pow_succ Nat.prime_two, show 2 - 1 = 1 by decide, mul_one] at he
  have cvt (j : ℕ) : q ^ j ≡ 1 [MOD N] ↔ orderOf (q : ZMod N) ∣ j := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_one, orderOf_dvd_iff_pow_eq_one]
  obtain ⟨r, _, er⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ((cvt _).mp he)
  have hr : n ≤ r := by
    by_contra! h
    have e : m ≡ 1 [MOD N] :=
      (cvt (2 ^ n)).mpr (by rw [er]; exact pow_dvd_pow _ h.le)
    have hm : 1 < m := one_lt_pow₀ hq (by positivity)
    have lt : m < N := lt_trans (Nat.lt_succ_self m) Nat.lt_two_pow_self
    change m % N = 1 % N at e
    rw [Nat.mod_eq_of_lt lt, Nat.mod_eq_of_lt (hm.trans lt)] at e
    exact hm.ne' e
  exact dvd_trans (by rw [er]; exact pow_dvd_pow _ hr) ((cvt k).mp per)

theorem frobenius_modulo_inertia : Statements.FrobeniusModuloInertia := by
  intro F L _ _ _ _ _ p P odd prime lies φ act
  rw [Ideal.mem_of_liesOver P p.asIdeal, map_ofNat] at odd
  let q := Nat.card (𝓞 F ⧸ p.asIdeal)
  have : Finite (𝓞 F ⧸ p.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient p.ne_bot
  have : Fintype (𝓞 F ⧸ p.asIdeal) := Fintype.ofFinite _
  have hq : 1 < q := by
    unfold q
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed F
  have oq : Odd q := by
    apply Nat.not_even_iff_odd.mp
    intro ev
    have e := frobenius_root prime odd φ q act
      (n := 1) (ζ := -1) (by norm_num)
    rw [map_neg, map_one, ev.neg_one_pow] at e
    norm_num at e
  suffices h : ∀ n : ℕ, ∃ U : Subgroup Gal(L/F), IsOpen (U : Set Gal(L/F)) ∧
      P.inertia Gal(L/F) ≤ U ∧ ∀ k : ℕ, φ ^ k ∈ U → 2 ^ n ∣ k by
    refine ⟨fun n => ?_, h⟩
    obtain ⟨U, op, _, test⟩ := h n
    exact ⟨U, op, U.one_mem, test⟩
  intro n
  let m := q ^ (2 ^ n) + 1
  obtain ⟨ζ, prim⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot L (2 ^ m)
  refine ⟨_, stabilizer_isOpen_of_isIntegral (K := F) ζ, fun τ ht =>
    MulAction.mem_stabilizer_iff.mpr (inertia_root prime odd ht prim.pow_eq_one), ?_⟩
  intro k hk
  have action (r : ℕ) : (φ ^ r) ζ = ζ ^ (q ^ r) := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, map_pow,
        frobenius_root prime odd φ q act prim.pow_eq_one, ← pow_mul, ← pow_succ']
  have eq : ζ ^ (q ^ k) = ζ ^ 1 :=
    (action k).symm.trans ((MulAction.mem_stabilizer_iff.mp hk).trans (pow_one ζ).symm)
  apply two_power_period hq oq n k
  have e := (prim.isOfFinOrder (by positivity)).pow_eq_pow_iff_modEq.mp eq
  rwa [← prim.eq_orderOf] at e

end B0198.RamifiedCharacters
