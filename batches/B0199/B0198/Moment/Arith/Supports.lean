module

public import B0198.Arithmetic.SquareClassSupport
public import B0198.Arithmetic.DiscriminantSupport
public import B0198.Arithmetic.PrimeIdealChebyshev
public import B0198.Arithmetic.PrimeSquares

@[expose] public section

namespace B0198.Moment.Arith

open B0198.Arithmetic NumberField
open scoped Classical

variable {F : Type*} [Field F] [NumberField F]

def oddPrimes (S : Finset (PrimeIdeal F)) (a : SquareClass F) : Set (PrimeIdeal F) :=
  {p | p ∉ S ∧ ¬ Even (ord p (Quotient.out a))}

theorem even_ord_out_iff (p : PrimeIdeal F) (a : SquareClass F) :
    Even (ord p (Quotient.out a)) ↔ valuationParity p a = 1 := by
  conv_rhs => rw [← QuotientGroup.out_eq' a]
  rw [valuationParity_mk, ofAdd_eq_one, ZMod.intCast_zmod_eq_zero_iff_dvd, even_iff_two_dvd]
  norm_num

theorem even_ord_out_mk_iff (p : PrimeIdeal F) (x : Fˣ) :
    Even (ord p (Quotient.out (QuotientGroup.mk x : SquareClass F))) ↔ Even (ord p x) := by
  rw [even_ord_out_iff, valuationParity_mk, ofAdd_eq_one, ZMod.intCast_zmod_eq_zero_iff_dvd,
    even_iff_two_dvd]
  norm_num

theorem even_ord_out_mul_iff (p : PrimeIdeal F) (a c : SquareClass F) :
    Even (ord p (Quotient.out (a * c))) ↔ (Even (ord p (Quotient.out a)) ↔
      Even (ord p (Quotient.out c))) := by
  simp only [even_ord_out_iff, map_mul]
  generalize valuationParity p a = x
  generalize valuationParity p c = y
  revert x y
  change ∀ x y : ZMod 2, x + y = 0 ↔ (x = 0 ↔ y = 0)
  decide

theorem mem_outsideParity_ker_iff (S : Finset (PrimeIdeal F)) (a : SquareClass F) :
    a ∈ (outsideParity S).ker ↔ ∀ p : PrimeIdeal F, p ∉ S → Even (ord p (Quotient.out a)) := by
  conv_lhs => rw [← QuotientGroup.out_eq' a]
  rw [mem_outsideParity_ker]
  refine forall_congr' fun p => forall_congr' fun _ => ?_
  rw [even_iff_two_dvd]
  norm_num

theorem oddPrimes_fibre_bound (S : Finset (PrimeIdeal F)) :
    ∃ C : ℕ, ∀ s : Set (PrimeIdeal F),
      {a | oddPrimes S a = s}.Finite ∧ {a | oddPrimes S a = s}.ncard ≤ C := by
  have hk : (↑(outsideParity S).ker : Set (SquareClass F)).Finite :=
    Set.finite_coe_iff.mp (finite_outsideParity_ker S)
  refine ⟨(↑(outsideParity S).ker : Set (SquareClass F)).ncard, fun s => ?_⟩
  rcases Set.eq_empty_or_nonempty {a | oddPrimes S a = s} with he | ⟨a₀, ha₀⟩
  · rw [he]
    exact ⟨Set.finite_empty, by simp⟩
  have hsub : {a | oddPrimes S a = s} ⊆
      (fun k => a₀ * k) '' (↑(outsideParity S).ker : Set (SquareClass F)) := by
    intro a ha
    refine ⟨a₀⁻¹ * a, ?_, mul_inv_cancel_left a₀ a⟩
    rw [SetLike.mem_coe, mem_outsideParity_ker_iff]
    intro p hp
    have e : p ∈ oddPrimes S a ↔ p ∈ oddPrimes S a₀ := by
      rw [show oddPrimes S a = s from ha, show oddPrimes S a₀ = s from ha₀]
    simp only [oddPrimes, Set.mem_ofPred_eq, hp, not_false_eq_true, true_and,
      not_iff_not] at e
    rw [even_ord_out_mul_iff, e]
    have h1 : Even (ord p (Quotient.out (a₀⁻¹ * a₀))) := by
      rw [inv_mul_cancel, even_ord_out_iff, map_one]
    rw [even_ord_out_mul_iff] at h1
    exact h1
  exact ⟨(hk.image _).subset hsub,
    (Set.ncard_le_ncard hsub (hk.image _)).trans (Set.ncard_image_le hk)⟩

theorem oddPrimes_discriminant (S : Finset (PrimeIdeal F))
    (hS : ∀ p : PrimeIdeal F, (2 : 𝓞 F) ∈ p.asIdeal → p ∈ S) (a : SquareClass F) :
    0 < discriminantNorm a ∧ (oddPrimes S a).Finite ∧
      (discriminantNorm a : ℝ) * localWeight S (localize S a) =
        ∏ᶠ p ∈ oddPrimes S a, primeNorm p := by
  obtain ⟨hpos, s, hs, he⟩ := discriminantSupport F S hS (Quotient.out a)
  simp only [QuotientGroup.out_eq'] at hpos he
  have ho : oddPrimes S a = ↑s := Set.ext fun p => (hs p).symm
  refine ⟨hpos, by rw [ho]; exact s.finite_toSet, ?_⟩
  rw [he, ho, finprod_mem_coe_finset]

theorem card_primes_le (Y : ℝ) (hY : 0 ≤ Y) :
    ({p : PrimeIdeal F | primeNorm p ≤ Y}.ncard : ℝ) ≤ 2 * Module.finrank ℚ F * Y := by
  have hs : {p : PrimeIdeal F | primeNorm p ≤ Y} = ↑(primesUpTo F Y) :=
    Set.ext fun p => (mem_primesUpTo hY p).symm
  rw [hs, Set.ncard_coe_finset]
  have hc := primeIdeal_chebyshev F Y hY
  have hl : ∀ p ∈ primesUpTo F Y, Real.log 2 ≤ Real.log (primeNorm p) :=
    fun p _ => Real.log_le_log two_pos (primeNorm_two_le p)
  have hsum := Finset.card_nsmul_le_sum _ _ _ hl
  rw [nsmul_eq_mul] at hsum
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [h4] at hc
  have key : ((primesUpTo F Y).card : ℝ) * Real.log 2 ≤
      2 * Module.finrank ℚ F * Y * Real.log 2 := by
    linarith
  exact le_of_mul_le_mul_right key h2

end B0198.Moment.Arith
