module

public import B0185.Arrays.Sampling
public import B0185.Continuity.Cap

@[expose] public section

noncomputable section

namespace B0185

open B0184

open Finset Real Classical Filter Topology

variable {A B : Type} [Fintype A] [Fintype B] {P : Table A B} {k : ℕ}

theorem LineBound.test {w : Grid A B k → ℝ} {f : Grid A B k → Fin k → A × B}
    (h : LineBound w f) : LineTest w f := by
  intro x y a b c d hab hac had hbc hbd hcd
  let φ := fun u : Fin k → A × B => lineValue u x y a b c d
  have he : ∀ Q, IsProductTable Q → sampleMean φ Q = 0 := by
    intro Q hQ
    unfold sampleMean φ
    rw [iid_lineValue hQ.1.2 hab hac had hbc hbd hcd, hQ.2 x y, sub_self]
    norm_num
  have h1 := h φ 0 fun Q hQ => (he Q hQ).le
  have h2 := h (fun u => -φ u) 0 fun Q hQ => by
    simp only [sampleMean, mul_neg, sum_neg_distrib]
    change -sampleMean φ Q ≤ 0
    rw [he Q hQ, neg_zero]
  simp only [mul_neg, sum_neg_distrib] at h2
  have heq : ∑ g, w g * φ (f g) = 0 := by linarith
  rw [← heq, prob_eq_sum_indic, prob_eq_sum_indic, prob_eq_sum_indic, mul_sum,
    ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun g _ => by unfold φ lineValue; ring

theorem linearTests_of_approximation (h : LabelApproximation P) : LinearTests P := by
  intro k _
  obtain ⟨w, hw, hs, he, hp, hr, hc⟩ := sampling_law h k
  exact ⟨w, hw, hs, he, hp, fun i => (hr i).test, fun j => (hc j).test⟩

theorem linearTests_of_zero (hP : IsLaw P) (h : T P = 0) : LinearTests P :=
  linearTests_of_approximation fun _ => label_approximation hP h

theorem independent_of_arrays (hP : IsLaw P) (h : ArrayTests P) (δ : ℝ) (hd : 0 < δ) :
    ∃ r : Extension P, mutualInfo r.μ r.C r.D = 0 ∧ r.costT < δ := by
  let d := cellCount P
  have hc : Continuous fun t : ℝ => 2 * entropyModulus d (2 * √((d : ℝ) * t)) :=
    continuous_const.mul ((continuous_entropyModulus _).comp
      (continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.mul continuous_id))))
  have ht := (hc.tendsto 0).comp (tendsto_const_div_atTop_nhds_zero_nat (50 * (d : ℝ)))
  simp only [mul_zero, Real.sqrt_zero, entropyModulus_zero] at ht
  obtain ⟨k, hk, hu⟩ := ((eventually_ge_atTop 4).and (ht.eventually (gt_mem_nhds hd))).exists
  obtain ⟨r, hr, -, -, hb⟩ := array_extension hP (by omega : 0 < k) (h k hk)
  exact ⟨r, hr, hb.trans_lt hu⟩

end B0185
