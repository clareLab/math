module

public import B0198.Moment.Arith.SplitCounts
public import B0198.Moment.Arith.MomentBounds

@[expose] public section

namespace B0198.Moment.Arith

open B0198.Arithmetic B0198.Twists NumberField Finset Filter Topology
open scoped Classical

theorem supportMoments : SupportMoments := by
  intro F L _ _ _ _ _ S hS Ks hKs Is δ hδ hI
  refine ⟨23, 1, by norm_num, one_pos, fun M => ?_, fun h => support_moment_bound S hS h⟩
  have hR1 : RapidlyDecreasing fun X a =>
      23 * Real.log (Real.log X) < ((supportFinset S a).card : ℝ) := by
    obtain ⟨A, -, h⟩ := card_many_primes_le S hS
    exact fun M => ⟨A * M.factorial, h M⟩
  have hR2 : RapidlyDecreasing fun X a => Real.log (Real.log X) ^ (1 / 10 : ℝ) <
      ((supportFinset S a ∩ primesUpTo F (Real.exp (Real.log (Real.log X) ^ 8))).card : ℝ) := by
    obtain ⟨A, -, h⟩ := card_many_small_primes_le S hS
    exact fun M => ⟨A * (10 * M).factorial, h M⟩
  have hR3 := rapidlyDecreasing_window S hS
  have hR4 := rapidlyDecreasing_cell S hS
  have hR5 := rapidlyDecreasing_product S hS
  have hR6 := RapidlyDecreasing.exists_mem Ks fun K hK =>
    RapidlyDecreasing.exists_mem Is fun I hI' =>
      rapidlyDecreasing_split (L := L) S hS K (hKs K hK) I hδ (hI I hI')
  have hR : RapidlyDecreasing (fun X a => ¬ Regular S Ks Is 23 1 X a) := by
    refine (((((hR1.or hR2).or hR3).or hR4).or hR5).or hR6).mono
      (Eventually.of_forall fun X a _ hreg => ?_)
    by_contra hcon
    obtain ⟨hA, h6⟩ := not_or.mp hcon
    obtain ⟨hB, h5⟩ := not_or.mp hA
    obtain ⟨hC, h4⟩ := not_or.mp hB
    obtain ⟨hD, h3⟩ := not_or.mp hC
    obtain ⟨h1, h2⟩ := not_or.mp hD
    apply hreg
    have hc1 : ((({p | p ∉ S ∧ ¬ Even (ord p (Quotient.out a))} : Set (PrimeIdeal F)).ncard : ℕ)
        : ℝ) ≤ 23 * Real.log (Real.log X) := by
      rw [show ({p | p ∉ S ∧ ¬ Even (ord p (Quotient.out a))} : Set (PrimeIdeal F)) =
        ↑(supportFinset S a) from (coe_supportFinset S a).symm, Set.ncard_coe_finset]
      exact not_lt.mp h1
    have hsmall : {p ∈ ({p | p ∉ S ∧ ¬ Even (ord p (Quotient.out a))} : Set (PrimeIdeal F)) |
        primeNorm p ≤ Real.exp (Real.log (Real.log X) ^ 8)} =
        ↑(supportFinset S a ∩ primesUpTo F (Real.exp (Real.log (Real.log X) ^ 8))) := by
      ext p
      rw [Finset.coe_inter, Set.mem_inter_iff, Finset.mem_coe, Finset.mem_coe,
        mem_supportFinset, mem_primesUpTo (Real.exp_pos _).le]
      rfl
    unfold Regular
    intro b Z ρ s large small cell ll split
    refine ⟨hc1, ?_, not_not.mp h3, not_not.mp h4, ?_, ?_⟩
    · show (({p ∈ ({p | p ∉ S ∧ ¬ Even (ord p (Quotient.out a))} : Set (PrimeIdeal F)) |
        primeNorm p ≤ Real.exp (Real.log (Real.log X) ^ 8)}.ncard : ℕ) : ℝ) ≤
          Real.log (Real.log X) ^ (1 / 10 : ℝ)
      rw [hsmall, Set.ncard_coe_finset]
      exact not_lt.mp h2
    · by_contra hc5
      exact h5 ⟨hc1, hc5⟩
    · intro K hK I hI'
      by_contra hc
      exact h6 ⟨K, hK, I, hI', hc⟩
  exact mass_mul_le _ hR M

end B0198.Moment.Arith
