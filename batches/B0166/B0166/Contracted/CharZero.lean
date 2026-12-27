module

public import B0166.Contracted.Frobenius
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.RingTheory.Valuation.LocalSubring

@[expose] public section

noncomputable section

namespace B0166

open Module

theorem exists_valuationSubring_prime (F : Type*) [Field F] [CharZero F] {p : ℕ}
    (hp : p.Prime) : ∃ B : ValuationSubring F, B.valuation (p : F) < 1 := by
  have hpA : (p : F) ∈ (⊥ : Subring F) := Subring.mem_bot.mpr ⟨p, by simp⟩
  let P : (⊥ : Subring F) := ⟨p, hpA⟩
  have hI : Ideal.span {P} ≠ ⊤ := by
    intro htop
    have h1 : (1 : (⊥ : Subring F)) ∈ Ideal.span {P} := htop ▸ Submodule.mem_top
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp h1
    obtain ⟨m, hm⟩ := Subring.mem_bot.mp a.2
    have hval : (a : F) * (p : F) = 1 := by
      have := congrArg Subtype.val ha
      simpa [P] using this
    have hcast : ((m * p : ℤ) : F) = ((1 : ℤ) : F) := by
      rw [Int.cast_mul, hm, Int.cast_natCast, hval, Int.cast_one]
    have hmp : m * (p : ℤ) = 1 := Int.cast_injective hcast
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hmp with ⟨-, h⟩ | ⟨-, h⟩
    · have := hp.two_le
      omega
    · omega
  obtain ⟨B, -, hB⟩ := Ideal.image_subset_nonunits_valuationSubring (Ideal.span {P}) hI
  refine ⟨B, ?_⟩
  have : (p : F) ∈ B.nonunits := hB ⟨P, Ideal.subset_span rfl, rfl⟩
  exact B.mem_nonunits_iff.mp this

theorem residue_charP {F : Type*} [Field F] (B : ValuationSubring F) {p : ℕ} (hp : p.Prime)
    (hB : B.valuation (p : F) < 1) : CharP (IsLocalRing.ResidueField B) p := by
  refine (CharP.charP_iff_prime_eq_zero hp).mpr ?_
  rw [← map_natCast (IsLocalRing.residue B), IsLocalRing.residue_eq_zero_iff,
    ValuationSubring.valuation_lt_one_iff]
  simpa using hB

theorem spanPowersNonzero_charZero (F : Type) [Field F] [CharZero F] (p : ℕ) (hp : p.Prime)
    (a : ℕ) : SpanPowersNonzero F (p ^ a) := by
  have : Fact p.Prime := ⟨hp⟩
  have hq : 1 ≤ p ^ a := Nat.one_le_pow _ _ hp.pos
  intro S _ _ X hX f hf hf0 hzero
  classical
  obtain ⟨s, c, hsX, hc, rfl⟩ := span_contractedOf_finset X hf
  have hs : InjectivePowers (p ^ a) (s : Set S) :=
    ⟨hX.1.mono hsX, fun x hx => hX.2 x (hsX hx)⟩
  obtain ⟨j0, hj0, hj00⟩ := exists_nonzero_letter s c hf0
  obtain ⟨B, hB⟩ := exists_valuationSubring_prime F hp
  have hne : (s.filter (· ≠ 0)).Nonempty := ⟨j0, by simp [hj0, hj00]⟩
  obtain ⟨j, hj', hjmax⟩ := (s.filter (· ≠ 0)).exists_max_image (fun x => B.valuation (c x)) hne
  simp only [Finset.mem_filter] at hj'
  have hcj : c j ≠ 0 := hc j hj'.1
  have hb : ∀ x, x ∈ s ∧ x ≠ 0 → c x / c j ∈ B := by
    intro x hx
    rw [← ValuationSubring.valuation_le_one_iff, map_div₀]
    have h1 := hjmax x (by simp [hx.1, hx.2])
    have h2 : B.valuation (c j) ≠ 0 := by simpa using hcj
    exact div_le_one_of_le₀ h1 zero_le
  let b : S → B := fun x => if h : x ∈ s ∧ x ≠ 0 then ⟨c x / c j, hb x h⟩ else 0
  have hbval : ∀ x ∈ s, x ≠ 0 → (b x : F) = c x / c j := by
    intro x hx hx0
    simp [b, hx, hx0]
  have hbj : b j = 1 := Subtype.ext (by rw [hbval j hj'.1 hj'.2, div_self hcj]; rfl)
  let g : ContractedSemigroupAlgebra B S := ∑ x ∈ s, b x • contractedOf B x
  have hg : mapContracted B.subtype g = (c j)⁻¹ • ∑ x ∈ s, c x • contractedOf F x := by
    rw [mapContracted_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [mapContracted_smul, mapContracted_of, smul_smul]
    by_cases hx0 : x = 0
    · simp [hx0, contractedOf_zero]
    · congr 1
      rw [ValuationSubring.coe_subtype, hbval x hx hx0, div_eq_inv_mul]
  have hpow : power (contractedProduct B S) (p ^ a) g = 0 := by
    apply mapContracted_injective B.subtype Subtype.val_injective
    rw [mapContracted_power, hg, power_smul _ hq, ← contractedPow_eq, hzero, smul_zero,
      mapContracted_zero]
  have := residue_charP B hp hB
  have hmap := mapContracted_power (IsLocalRing.residue B) (p ^ a) g
  rw [hpow, mapContracted_zero] at hmap
  have hrg : mapContracted (IsLocalRing.residue B) g =
      ∑ x ∈ s, (IsLocalRing.residue B) (b x) • contractedOf _ x := by
    simp only [g, mapContracted_sum, mapContracted_smul, mapContracted_of]
  rw [hrg] at hmap
  exact frobenius_contracted_ne_zero p a s hs (fun x => IsLocalRing.residue B (b x)) hj'.1 hj'.2
    (by rw [hbj, map_one, one_pow]; exact one_ne_zero) hmap.symm

end B0166
