module

public import B0116.Information.Conditional

@[expose] public section

namespace B0116

open Real Finset

noncomputable section

theorem entropyGap_sum_le {ι κ : Type*} (s : Finset κ) (T : Finset ι) (u : κ → ι → ℝ)
    (hu : ∀ k ∈ s, ∀ r ∈ T, 0 ≤ u k r) :
    ∑ k ∈ s, entropyGap T (u k) ≤ entropyGap T fun r => ∑ k ∈ s, u k r := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp [entropyGap]
  | cons a s ha ih =>
    rw [sum_cons]
    have h := entropyGap_add_ge (T := T) (u := u a) (v := fun r => ∑ k ∈ s, u k r)
      (fun r hr => hu a (mem_cons_self a s) r hr)
      fun r hr => sum_nonneg fun k hk => hu k (mem_cons.2 (Or.inr hk)) r hr
    have e : (fun r => u a r + ∑ k ∈ s, u k r) = fun r => ∑ k ∈ cons a s ha, u k r := by
      funext r
      rw [sum_cons]
    rw [e] at h
    have := ih fun k hk r hr => hu k (mem_cons.2 (Or.inr hk)) r hr
    linarith

theorem entropyGap_comp_le {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] (h : ι → κ)
    {u : ι → ℝ} (hu : ∀ r, 0 ≤ u r) :
    entropyGap univ (fun c => ∑ r ∈ univ.filter fun r => h r = c, u r) ≤ entropyGap univ u := by
  unfold entropyGap
  have htot : ∑ c, ∑ r ∈ univ.filter (fun r => h r = c), u r = ∑ r, u r :=
    sum_fiberwise univ h u
  rw [htot]
  have hle : ∑ c, negMulLog (∑ r ∈ univ.filter (fun r => h r = c), u r) ≤
      ∑ c, ∑ r ∈ univ.filter (fun r => h r = c), negMulLog (u r) :=
    sum_le_sum fun c _ => B0039.negMulLog_sum_le _ fun r _ => hu r
  rw [sum_fiberwise univ h fun r => negMulLog (u r)] at hle
  linarith

theorem entropyGap_ge_mul_log {ι : Type*} (T : Finset ι) {u : ι → ℝ} (hu : ∀ r ∈ T, 0 ≤ u r)
    {c : ℝ} (hc : 0 < c) (hle : ∀ r ∈ T, u r ≤ c) :
    (∑ r ∈ T, u r) * Real.log ((∑ r ∈ T, u r) / c) ≤ entropyGap T u := by
  set U := ∑ r ∈ T, u r with hU
  have hU0 : 0 ≤ U := sum_nonneg hu
  rcases hU0.eq_or_lt with hU0' | hU0'
  · rw [← hU0', zero_mul]
    exact entropyGap_nonneg hu
  unfold entropyGap
  have hpt : ∀ r ∈ T, u r * Real.log (U / c) ≤ negMulLog (u r) + u r * Real.log U := by
    intro r hr
    rw [Real.log_div hU0'.ne' hc.ne', Real.negMulLog]
    rcases (hu r hr).eq_or_lt with h0 | h0
    · rw [← h0]
      simp
    · have hlog : Real.log (u r) ≤ Real.log c := Real.log_le_log h0 (hle r hr)
      nlinarith [mul_le_mul_of_nonneg_left hlog h0.le]
  have h := sum_le_sum hpt
  rw [← sum_mul, sum_add_distrib, ← sum_mul, ← hU] at h
  have e : negMulLog U = -(U * Real.log U) := by rw [Real.negMulLog]; ring
  rw [e]
  linarith

end

end B0116
