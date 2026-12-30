module

public import B0194.Groups.TotalDegreeValuation
public import Mathlib.Algebra.Polynomial.Splits

@[expose] public noncomputable section

namespace B0194

open Polynomial

variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
  (v : Valuation K Γ) {b : Γ}

theorem valuation_coeff_prod_le (hb : 1 ≤ b) (s : Multiset K) (hs : ∀ x ∈ s, v x ≤ b) (i : ℕ) :
    v ((s.map (X - C ·)).prod.coeff i) ≤ b ^ s.card := by
  induction s using Multiset.induction_on generalizing i with
  | empty =>
    rw [Multiset.map_zero, Multiset.prod_zero, Multiset.card_zero, pow_zero, coeff_one]
    split <;> simp
  | cons a s ih =>
    have ha := hs a (Multiset.mem_cons_self _ _)
    have hc := ih fun x hx => hs x (Multiset.mem_cons_of_mem hx)
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']
    cases i with
    | zero =>
      rw [sub_mul, coeff_sub, coeff_X_mul_zero, coeff_C_mul, zero_sub, v.map_neg, map_mul]
      exact mul_le_mul ha (hc 0) zero_le zero_le
    | succ i =>
      rw [coeff_X_sub_C_mul]
      apply v.map_sub_le
      · exact le_trans (hc i) (le_mul_of_one_le_left zero_le hb)
      rw [map_mul]
      exact mul_le_mul ha (hc _) zero_le zero_le

theorem valuation_coeff_le_of_roots (hb : 1 ≤ b) {p : K[X]} (hm : p.Monic) (hs : p.Splits)
    (hr : ∀ x ∈ p.roots, v x ≤ b) (i : ℕ) : v (p.coeff i) ≤ b ^ p.natDegree := by
  have he := valuation_coeff_prod_le v hb p.roots hr i
  rwa [← hs.eq_prod_roots_of_monic hm, ← hs.natDegree_eq_card_roots] at he

theorem finite_polynomials_of_coefficients {R : Type*} [CommRing R] {S : Set R}
    (hs : S.Finite) (d : ℕ) :
    {p : R[X] | p.natDegree ≤ d ∧ ∀ i, p.coeff i ∈ S}.Finite := by
  let T := {p : R[X] | p.natDegree ≤ d ∧ ∀ i, p.coeff i ∈ S}
  have : Finite S := hs.to_subtype
  let f : T → Fin (d + 1) → S := fun p i => ⟨_, p.property.2 i⟩
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective f
  intro p q h
  apply Subtype.ext
  ext i
  by_cases hi : i ≤ d
  · exact congrArg (fun w : Fin (d + 1) → S => (w ⟨i, Nat.lt_succ_of_le hi⟩).val) h
  have hl := lt_of_not_ge hi
  rw [coeff_eq_zero_of_natDegree_lt (p.property.1.trans_lt hl),
    coeff_eq_zero_of_natDegree_lt (q.property.1.trans_lt hl)]

theorem finite_roots_of_bounded_conjugates {R : Type*} [CommRing R] (f : R →+* K)
    (hf : ∀ a : Γ, {x : R | v (f x) ≤ a}.Finite) (hb : 1 ≤ b) (d : ℕ) :
    {x : K | ∃ p : R[X], p.Monic ∧ p.natDegree ≤ d ∧ (p.map f).Splits ∧
      (∀ y ∈ (p.map f).roots, v y ≤ b) ∧ (p.map f).IsRoot x}.Finite := by
  let T := {p : R[X] | p.natDegree ≤ d ∧ ∀ i, v (f (p.coeff i)) ≤ b ^ d}
  have ht : T.Finite := finite_polynomials_of_coefficients (hf _) d
  have he : (⋃ p ∈ T ∩ {q | q.Monic}, {x | (p.map f).IsRoot x}).Finite := by
    refine (ht.inter_of_left _).biUnion fun p hp => ?_
    exact finite_setOfPred_isRoot (Monic.ne_zero (Monic.map f hp.2))
  refine he.subset ?_
  rintro x ⟨p, hm, hd, hs, hr, hx⟩
  refine Set.mem_iUnion₂.mpr ⟨p, ⟨⟨hd, ?_⟩, hm⟩, hx⟩
  intro i
  rw [← coeff_map]
  refine (valuation_coeff_le_of_roots v hb (hm.map f) hs hr i).trans ?_
  exact pow_le_pow_right₀ hb (natDegree_map_le.trans hd)

end B0194
