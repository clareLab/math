module

public import B0198.RamifiedCharacters.Arithmetic.QuadraticKummer
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.Topology.LocallyConstant.Basic

public section

namespace B0198.RamifiedCharacters

open B0198.Arithmetic NumberField
open scoped Pointwise

variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]

attribute [local instance] Ideal.Quotient.field

theorem residue_characteristic (p : PrimeIdeal F) (odd : (2 : 𝓞 F) ∉ p.asIdeal) :
    ringChar (𝓞 F ⧸ p.asIdeal) ≠ 2 := by
  intro e
  apply odd
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_ofNat]
  have : CharP (𝓞 F ⧸ p.asIdeal) 2 := ringChar.of_eq e
  simpa using CharP.cast_eq_zero (𝓞 F ⧸ p.asIdeal) 2

theorem nonsquare_residues (S : Finset (PrimeIdeal F))
    (odd : ∀ p ∈ S, (2 : 𝓞 F) ∉ p.asIdeal) :
    ∃ a : 𝓞 F, a ≠ 0 ∧ ∀ p ∈ S, ¬ IsSquare (Ideal.Quotient.mk p.asIdeal a) := by
  classical
  by_cases ne : S.Nonempty
  · have ex (p : S) : ∃ t : 𝓞 F ⧸ p.val.asIdeal, ¬ IsSquare t := by
      have : Finite (𝓞 F ⧸ p.val.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient p.val.ne_bot
      exact FiniteField.exists_nonsquare (residue_characteristic p.val (odd _ p.property))
    choose t ht using ex
    obtain ⟨a, ha⟩ := Ideal.pi_quotient_surjective (I := fun p : S => p.val.asIdeal)
      (fun p q h => p.val.isCoprime_of_ne q.val (fun e => h (Subtype.ext e))) t
    have ns (p : PrimeIdeal F) (hp : p ∈ S) : ¬ IsSquare (Ideal.Quotient.mk p.asIdeal a) := by
      have e : Ideal.Quotient.mk p.asIdeal a = t ⟨p, hp⟩ := ha ⟨p, hp⟩
      rw [e]
      exact ht _
    refine ⟨a, ?_, ns⟩
    obtain ⟨p, hp⟩ := ne
    intro e
    apply ns p hp
    rw [e, map_zero]
    exact ⟨0, by simp⟩
  exact ⟨1, one_ne_zero, fun p hp => (ne ⟨p, hp⟩).elim⟩

theorem nonsquare_frobenius (p : PrimeIdeal F) (P : Ideal (𝓞 L))
    (odd : (2 : 𝓞 F) ∉ p.asIdeal) (pr : P.IsPrime) (lies : P.LiesOver p.asIdeal)
    (a : 𝓞 F) (ns : ¬ IsSquare (Ideal.Quotient.mk p.asIdeal a))
    (z : L) (hz : z ^ 2 = algebraMap F L a.val) :
    (∀ g ∈ P.inertia Gal(L/F), g z = z) ∧
    ∀ y : Gal(L/F), (∀ b : 𝓞 L, y • b - b ^ Nat.card (𝓞 F ⧸ p.asIdeal) ∈ P) → y z ≠ z := by
  have int : IsIntegral ℤ z := by
    apply IsIntegral.of_pow zero_lt_two
    rw [hz]
    exact (RingOfIntegers.isIntegral_coe a).algebraMap
  let w : 𝓞 L := ⟨z, int⟩
  have hw : w ^ 2 = algebraMap (𝓞 F) (𝓞 L) a := RingOfIntegers.ext hz
  have nz : Ideal.Quotient.mk p.asIdeal a ≠ 0 := by
    intro h
    exact ns ⟨0, by rw [h, mul_zero]⟩
  have nw : w ∉ P := by
    intro h
    apply nz
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_of_liesOver P p.asIdeal, ← hw, sq]
    exact P.mul_mem_left w h
  constructor
  · intro g hg
    rcases root_sign hz g with e | e
    · exact e
    have neg : g • w = -w := RingOfIntegers.ext e
    have hi := (Ideal.mem_inertia.mp hg) w
    rw [neg, sub_eq_add_neg, ← neg_add, ← two_mul] at hi
    rw [Ideal.mem_of_liesOver P p.asIdeal, map_ofNat] at odd
    exact False.elim (nw ((pr.mem_or_mem (P.neg_mem_iff.mp hi)).resolve_left odd))
  intro y act eq
  have : Finite (𝓞 F ⧸ p.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient p.ne_bot
  let _ := Fintype.ofFinite (𝓞 F ⧸ p.asIdeal)
  have hc := residue_characteristic p odd
  let q := Fintype.card (𝓞 F ⧸ p.asIdeal)
  have hq : q % 2 = 1 := FiniteField.odd_card_of_char_ne_two hc
  have rel : w ^ q = (algebraMap (𝓞 F) (𝓞 L) a) ^ (q / 2) * w := by
    rw [← hw, ← pow_mul, ← pow_succ, show 2 * (q / 2) + 1 = q by omega]
  have e := act w
  rw [show y • w = w from RingOfIntegers.ext eq, Nat.card_eq_fintype_card, rel,
    ← one_sub_mul] at e
  have h := (pr.mem_or_mem e).resolve_right nw
  apply ns
  apply (FiniteField.isSquare_iff hc nz).mpr
  symm
  rw [← map_pow, ← map_one (Ideal.Quotient.mk p.asIdeal), Ideal.Quotient.eq,
    Ideal.mem_of_liesOver P p.asIdeal, map_sub, map_pow, map_one]
  exact h

theorem unramified_quadratic_character [IsAlgClosure F L] (S : Finset (PrimeIdeal F))
    (odd : ∀ p ∈ S, (2 : 𝓞 F) ∉ p.asIdeal) :
    ∃ χ : Gal(L/F) → Binary, IsLocallyConstant χ ∧ (∀ g h, χ (g * h) = χ g + χ h) ∧
      ∀ p ∈ S, ∀ P : Ideal (𝓞 L), P.IsPrime → P.LiesOver p.asIdeal →
      (∀ g ∈ P.inertia Gal(L/F), χ g = 0) ∧
      ∀ y : Gal(L/F), (∀ b : 𝓞 L, y • b - b ^ Nat.card (𝓞 F ⧸ p.asIdeal) ∈ P) → χ y = 1 := by
  obtain ⟨a, na, ns⟩ := nonsquare_residues S odd
  let u := Units.mk0 a.val (fun e => na (RingOfIntegers.ext e))
  let : TopologicalSpace Binary := ⊥
  have : DiscreteTopology Binary := ⟨rfl⟩
  obtain ⟨χ, z, hz, spec⟩ := character_of_root (L := L) u
  refine ⟨χ.val, (IsLocallyConstant.of_discrete (id : Binary → Binary)).comp_continuous
    χ.property.1, χ.property.2.1, ?_⟩
  intro p hp P pr lies
  obtain ⟨unr, frob⟩ := nonsquare_frobenius p P (odd p hp) pr lies a (ns p hp) z hz
  refine ⟨fun g hg => (spec g).mp (unr g hg), fun y hy => (binary_eq _ _).mpr ?_⟩
  exact iff_of_false (mt (spec y).mpr (frob y hy)) one_ne_zero

end B0198.RamifiedCharacters
