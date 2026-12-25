module

public import B0116.Information.Conditional

@[expose] public section

namespace B0116

open Real Finset

noncomputable section

theorem entropyGap_le_mul_log {ι : Type*} (T : Finset ι) {u : ι → ℝ} (hu : ∀ r ∈ T, 0 ≤ u r)
    {M : ℕ} (hM : #(T.filter fun r => u r ≠ 0) ≤ M) :
    entropyGap T u ≤ (∑ r ∈ T, u r) * Real.log M := by
  classical
  set T' := T.filter fun r => u r ≠ 0 with hT'
  have hsub : ∀ r ∈ T, r ∉ T' → u r = 0 := fun r hr h => by
    rw [hT', mem_filter, not_and, not_not] at h
    exact h hr
  have hU' : ∑ r ∈ T', u r = ∑ r ∈ T, u r := sum_subset (filter_subset _ T) hsub
  have hgap : entropyGap T u = entropyGap T' u := by
    unfold entropyGap
    rw [hU', sum_subset (filter_subset _ T) fun r hr h => by rw [hsub r hr h, negMulLog_zero]]
  rcases (sum_nonneg hu).eq_or_lt with h0 | h0
  · have hz : ∀ r ∈ T, u r = 0 := (sum_eq_zero_iff_of_nonneg hu).1 h0.symm
    rw [entropyGap_zero_of hz, ← h0, zero_mul]
  · set U := ∑ r ∈ T, u r with hU
    rw [hgap, entropyGap_eq_mul_sum (by rw [hU']; exact h0.ne'), hU']
    have hx : ∀ r ∈ T', 0 ≤ u r / U := fun r hr => div_nonneg (hu r (mem_filter.1 hr).1) h0.le
    have hs : ∑ r ∈ T', u r / U = 1 := by rw [← sum_div, hU', div_self h0.ne']
    have h := B0039.sum_negMulLog_le_logb_card T' hx hs
    rw [← sum_div, Real.logb, div_le_div_iff_of_pos_right (log_pos one_lt_two)] at h
    have hne : T'.Nonempty := by
      by_contra hne
      rw [not_nonempty_iff_eq_empty] at hne
      rw [hne, sum_empty] at hs
      exact zero_ne_one hs
    have hT'pos : (0 : ℝ) < #T' := Nat.cast_pos.2 (card_pos.2 hne)
    have hlog : Real.log #T' ≤ Real.log M :=
      Real.log_le_log hT'pos (by exact_mod_cast hM)
    nlinarith

theorem condEntropy_le_log {A B : Type*} [Fintype A] [Fintype B] {ν : A × B → ℝ}
    (hν : ∀ r, 0 ≤ ν r) (h1 : ∑ r, ν r = 1) {M : ℕ}
    (hM : ∀ a, #(univ.filter fun b => ν (a, b) ≠ 0) ≤ M) : condEntropy ν ≤ Real.log M := by
  have h2 : ∑ a, ∑ b, ν (a, b) = 1 := by
    rw [← h1, Fintype.sum_prod_type]
  unfold condEntropy
  calc ∑ a, entropyGap univ (fun b => ν (a, b))
      ≤ ∑ a, (∑ b, ν (a, b)) * Real.log M :=
        sum_le_sum fun a _ => entropyGap_le_mul_log univ (fun b _ => hν _) (hM a)
    _ = Real.log M := by rw [← sum_mul, h2, one_mul]

end

end B0116
