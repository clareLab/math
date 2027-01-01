module

public import B0198.Arithmetic.SieveLimit

public section

namespace B0198.Arithmetic

open Finset Filter
open scoped Classical Topology

variable {K : Type*} [Field K] [NumberField K] {m : IntegralIdeal K}

theorem rayCount_squarefree_le (m J : IntegralIdeal K) (s : Finset (PrimeIdeal K)) (Y : ℝ) :
    rayCount m J (fun I => Squarefree I.val) Y ≤ rayCount m J (avoidsSquares s) Y := by
  apply Nat.cast_le.mpr
  apply card_le_card
  intro I hi
  obtain ⟨hy, h, hr⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hy, avoidsSquares_of_squarefree h s, hr⟩

theorem rayCount_remainder (K : Type*) [Field K] [NumberField K] :
    ∃ C : ℝ, 0 < C ∧ ∀ (m J : IntegralIdeal K), IsCoprime J.val m.val →
      ∀ B Y : ℝ, 0 < B → 0 < Y →
        rayCount m J (avoidsSquares (sievingPrimes m B)) Y / Y ≤
          rayCount m J (fun I => Squarefree I.val) Y / Y + C / B := by
  obtain ⟨C, hc, h⟩ := squareDivisor_tail K
  refine ⟨C, hc, fun m J hj B Y hb hy => ?_⟩
  let t := (idealsUpTo K Y).filter fun d => B ≤ idealNorm d
  let u := (idealsUpTo K Y).filter fun I => ∃ d ∈ t, d ^ 2 ∣ I
  let f (P : IntegralIdeal K → Prop) :=
    (idealsUpTo K Y).filter fun I => P I ∧ rayEquivalent m I J
  have hs : f (avoidsSquares (sievingPrimes m B)) ⊆ f (fun I => Squarefree I.val) ∪ u := by
    intro I hi
    obtain ⟨hy', ha, hr⟩ := mem_filter.mp hi
    by_cases hI : Squarefree I.val
    · exact mem_union_left _ (mem_filter.mpr ⟨hy', hI, hr⟩)
    obtain ⟨d, hd, hn, hd'⟩ := exists_large_prime_square (hr.coprime hj) hI hb.le ha
    have ht : d ∈ t := mem_filter.mpr ⟨(mem_idealsUpTo hy.le d).mpr
      (hn.trans ((mem_idealsUpTo hy.le I).mp hy')), hd⟩
    exact mem_union_right _ (mem_filter.mpr ⟨hy', d, ht, hd'⟩)
  have he : rayCount m J (avoidsSquares (sievingPrimes m B)) Y ≤
      rayCount m J (fun I => Squarefree I.val) Y + (u.card : ℝ) := by
    rw [rayCount, rayCount, ← Nat.cast_add]
    exact Nat.cast_le.mpr ((card_le_card hs).trans (card_union_le _ _))
  have hu : (u.card : ℝ) ≤ C * Y / B :=
    h B Y hb hy.le t (fun d hd => (mem_filter.mp hd).2)
  refine (div_le_div_of_nonneg_right (he.trans (add_le_add le_rfl hu)) hy.le).trans_eq ?_
  rw [add_div, div_right_comm _ B Y, mul_div_cancel_right₀ _ hy.ne']

theorem rayCount_squarefree_limit {c : ℝ} (hc : 0 < c)
    (hl : ∀ I : IntegralIdeal K, IsCoprime I.val m.val →
      Tendsto (fun Y => rayCount m I (fun _ => True) Y / Y) atTop (𝓝 c)) :
    ∃ d : ℝ, 0 < d ∧ ∀ I : IntegralIdeal K, IsCoprime I.val m.val →
      Tendsto (fun Y => rayCount m I (fun J => Squarefree J.val) Y / Y) atTop (𝓝 d) := by
  let F (B : ℝ) := c * sieveProduct (sievingPrimes m B)
  let d := sInf (Set.range F)
  obtain ⟨b, hb, h⟩ := sieveProduct_lower K
  have hn := Set.range_nonempty F
  have hlow : c * b ∈ lowerBounds (Set.range F) := by
    rintro _ ⟨B, rfl⟩
    exact mul_le_mul_of_nonneg_left (h _) hc.le
  have hd : 0 < d := (mul_pos hc hb).trans_le (le_csInf hn hlow)
  refine ⟨d, hd, fun I hi => ?_⟩
  have ht (B : ℝ) :
      Tendsto (fun Y => rayCount m I (avoidsSquares (sievingPrimes m B)) Y / Y)
        atTop (𝓝 (F B)) :=
    rayCount_sieve_limit hc hl _ (fun _ hp => (mem_filter.mp hp).2) I hi
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨C, hC, hr⟩ := rayCount_remainder K
    let B := C / (d - a) + 1
    have hda : 0 < d - a := sub_pos.mpr ha
    have hB : 0 < B := by unfold B; positivity
    have he : C / B < d - a := by
      rw [div_lt_iff₀ hB, mul_comm, ← div_lt_iff₀ hda]
      exact lt_add_one _
    have hd' : d ≤ F B := csInf_le ⟨_, hlow⟩ (Set.mem_range_self B)
    have hlt : a + C / B < F B := by linarith
    filter_upwards [(ht B).eventually (lt_mem_nhds hlt), eventually_gt_atTop 0] with Y hy hy'
    exact lt_of_add_lt_add_right (hy.trans_le (hr m I hi B Y hB hy'))
  · intro a ha
    obtain ⟨_, ⟨B, rfl⟩, hb⟩ := exists_lt_of_csInf_lt hn ha
    filter_upwards [(ht B).eventually (gt_mem_nhds hb), eventually_gt_atTop 0] with Y hy hy'
    exact (div_le_div_of_nonneg_right (rayCount_squarefree_le _ _ _ _) hy'.le).trans_lt hy

end B0198.Arithmetic
