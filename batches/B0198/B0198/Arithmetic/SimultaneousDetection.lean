module

public import B0198.Arithmetic.MissedSupports

public section

namespace B0198.Arithmetic

open Finset NumberField Filter
open scoped Classical

variable {F K : Type*} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem missedSupports_sum_le {X b E D : ℝ} (hx : 1 < X) (hb : 1 ≤ b)
    (hc : 2 * b ^ 9 ≤ Real.log X) (he : 0 < E)
    (H : Finset (PrimeIdeal F) → Finset (RayCharacter K))
    (hh : ∀ t, ((H t).card : ℝ) ≤ D ^ (1 + t.card) ∧
      ∀ χ ∈ H t, primeProduct (allowedPrimes (F := F) χ b X) ≤ E * Real.log X) :
    (((primesUpTo F X).powerset.filter fun s =>
      (∏ p ∈ s, primeNorm p) ≤ X ∧ ((smallPart b s).card : ℝ) ≤ b ^ (1 / 10 : ℝ) ∧
      ∃ χ ∈ H (smallPart b s), missesPrime b s χ).card : ℝ) ≤
        2 * (1 + Module.finrank ℚ F * Real.log 4) * X * E *
          ∑ t ∈ (primesUpTo F (Real.exp (b ^ 8))).powerset,
            D ^ (1 + t.card) / supportNorm t := by
  let T := (primesUpTo F (Real.exp (b ^ 8))).powerset
  let A (t) := (H t).biUnion (missedSupports X b t)
  refine le_trans (b := ((T.biUnion A).card : ℝ)) (Nat.cast_le.mpr (card_le_card ?_)) ?_
  · intro s hs
    obtain ⟨hs, hn, ht, χ, hχ, hm⟩ := mem_filter.mp hs
    refine mem_biUnion.mpr ⟨smallPart b s, mem_powerset.mpr ?_,
      mem_biUnion.mpr ⟨χ, hχ, mem_filter.mpr ⟨hs, ?_, rfl, ht, hm⟩⟩⟩
    · exact fun p hp => (mem_primesUpTo (Real.exp_pos _).le p).mpr (mem_filter.mp hp).2
    · rwa [supportNorm, norm_supportIdeal]
  refine (Nat.cast_le.mpr (card_biUnion_le : (T.biUnion A).card ≤ _)).trans ?_
  rw [Nat.cast_sum, mul_sum]
  apply sum_le_sum
  intro t ht
  have ht' := mem_powerset.mp ht
  refine (Nat.cast_le.mpr (card_biUnion_le : (A t).card ≤ _)).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_sum fun χ hχ => missedSupports_bound hx hb hc he ht' χ
    ((hh t).2 χ hχ)).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hn := supportNorm_pos t
  have hx' := one_pos.trans hx
  refine (mul_le_mul_of_nonneg_right (hh t).1 (by positivity)).trans_eq ?_
  ring

theorem supportSieve : Statements.SupportSieve := by
  intro F K _ _ _ _ _ _ _ D hd
  have hd' := one_pos.trans_le hd
  obtain ⟨B, hB, h⟩ := allowedProduct_bound F K hd'
  let a := (8 * Module.finrank F K : ℝ)⁻¹
  have hn : (0 : ℝ) < Module.finrank F K := Nat.cast_pos.mpr Module.finrank_pos
  have ha : 0 < a := by unfold a; positivity
  let c := a / 2
  have hc : 0 < c := half_pos ha
  have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  let A := 2 * (1 + Module.finrank ℚ F * Real.log 4)
  have hA : 0 < A := by unfold A; positivity
  refine ⟨c, A * B * D, hc, by positivity, ?_⟩
  have ht := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [h, ht.eventually (smallPrime_sum F hd' hc), ht.eventually log_cutoff,
    ht.eventually (eventually_ge_atTop 1), eventually_gt_atTop 1] with X hp hs hl hb hx
  intro b H hh
  have hx' := one_pos.trans hx
  have he : 2 * b ^ 9 ≤ Real.log X := by
    exact hl.trans_eq (Real.exp_log (Real.log_pos hx))
  let E := B * Real.exp (-a * b)
  have hE : 0 < E := mul_pos hB (Real.exp_pos _)
  have hχ (t) : ((H t).card : ℝ) ≤ D ^ (1 + t.card) ∧
      ∀ χ ∈ H t, primeProduct (allowedPrimes (F := F) χ b X) ≤ E * Real.log X := by
    refine ⟨(hh t).1, fun χ hχ => ?_⟩
    obtain ⟨hne, hq, hm⟩ := (hh t).2 χ hχ
    exact (hp χ hne hq hm).trans_eq (mul_right_comm _ _ _)
  refine (missedSupports_sum_le hx hb he hE H hχ).trans ?_
  refine (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq ?_
  change A * X * (B * Real.exp (-a * b)) * (D * Real.exp (c * b)) =
    A * B * D * X * Real.exp (-c * b)
  rw [show -c * b = -a * b + c * b by unfold c; ring, Real.exp_add]
  ring

end B0198.Arithmetic
