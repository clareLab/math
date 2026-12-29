module

public import B0184.Rigidity.Estimates

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

theorem nonpos_of_forall_small {x s₀ : ℝ} {Φ : ℝ → ℝ} (hc : ContinuousAt Φ 0) (h0 : Φ 0 = 0)
    (hs₀ : 0 < s₀) (h : ∀ s, 0 < s → s ≤ s₀ → x ≤ Φ s) : x ≤ 0 := by
  refine le_of_not_gt fun hx => ?_
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.mp hc x hx
  have hs : 0 < min (δ / 2) s₀ := lt_min (half_pos hδ) hs₀
  have hd : dist (min (δ / 2) s₀) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hs]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have h1 := hδ' hd
  rw [h0, Real.dist_eq, sub_zero] at h1
  have h2 := h _ hs (min_le_right _ _)
  linarith [le_abs_self (Φ (min (δ / 2) s₀))]

variable {A B V : Type} [Fintype A] [Fintype B] [Fintype V] {P : Table A B} {m : ℕ}
variable (r : Extension (power P (m + 1))) {K : A × B → V → ℝ} {κ : ℝ}

theorem continuous_errorRate (P : Table A B) (κ : ℝ) : Continuous (errorRate P κ) := by
  unfold errorRate
  fun_prop

theorem errorRate_zero (P : Table A B) (κ : ℝ) : errorRate P κ 0 = 0 := by
  simp [errorRate]

theorem info_estimate (hP : IsLaw P) (h : FullChannel P K κ) (b₀ : (A × B) × V) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s ≤ 1) (hsκ : s ≤ κ / 2)
    (hg : blockGap r K r.C r.D ≤ (m + 1 : ℕ) * s ^ 4) {q : V → ℝ}
    (hL : ∀ z, 0 < P z → labelVector K (rowChannel P K) (columnChannel P K) z = q) :
    mutualInfo (channelWeight P K) (fun p => p.2) (fun p => p.1) ≤
      2 * entropyModulus (Fintype.card V) (errorRate P κ s) +
        2 * (s ^ 2 * residualConstant P) := by
  obtain ⟨C₂, D₂, hg2, hC, hD⟩ := block_core r hP h b₀ hs0 hs1 hsκ hg
  have hn : (0 : ℝ) < (m + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos m)
  have hib := info_block r hP h.channel C₂ D₂
  have hν := isLaw_blockLaw r h.channel
  have per : ∀ F : r.Ω → ℕ, ∀ i, mutualInfo (blockLaw r K) (fun ω => ω.2 i)
      (fun ω => (F ω.1, rest i ω.2)) ≤ entropyModulus (Fintype.card V)
        (labelError r K F (labelVector K (rowChannel P K) (columnChannel P K)) i) := by
    intro F i
    refine (mutualInfo_le_of_target hν (fun ω => ω.2 i) (fun ω => (F ω.1, rest i ω.2)) q).trans
      (le_of_eq ?_)
    congr 1
    refine sum_congr rfl fun ω _ => ?_
    rcases (hν.1 ω).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul, zero_mul]
    · rw [hL _ (source_pos r hP (blockLaw_pos_fst r h0) i)]
  have e0 : ∀ F : r.Ω → ℕ, ∀ i, 0 ≤
      labelError r K F (labelVector K (rowChannel P K) (columnChannel P K)) i := fun F i =>
    sum_nonneg fun ω _ => mul_nonneg (hν.1 ω) (sum_nonneg fun _ _ => abs_nonneg _)
  have sC := (sum_le_sum fun i (_ : i ∈ univ) => per C₂ i).trans
    (sum_entropyModulus (Fintype.card V) _ (e0 C₂) hC)
  have sD := (sum_le_sum fun i (_ : i ∈ univ) => per D₂ i).trans
    (sum_entropyModulus (Fintype.card V) _ (e0 D₂) hD)
  rw [mul_div_cancel_left₀ _ hn.ne'] at sC sD
  have key : ((m + 1 : ℕ) : ℝ) * mutualInfo (channelWeight P K) (fun p => p.2) (fun p => p.1) ≤
      ((m + 1 : ℕ) : ℝ) * (2 * entropyModulus (Fintype.card V) (errorRate P κ s) +
        2 * (s ^ 2 * residualConstant P)) := by
    nlinarith
  exact le_of_mul_le_mul_left key hn

theorem label_estimate (hP : IsLaw P) (h : FullChannel P K κ) (b₀ : (A × B) × V) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s ≤ 1) (hsκ : s ≤ κ / 2)
    (hg : blockGap r K r.C r.D ≤ (m + 1 : ℕ) * s ^ 4) (z₀ : A × B) {sep : ℝ} (hsep0 : 0 < sep)
    (hsep : ∀ z z', 0 < P z → 0 < P z' →
      labelVector K (rowChannel P K) (columnChannel P K) z ≠
        labelVector K (rowChannel P K) (columnChannel P K) z' →
      sep ≤ ∑ w, |labelVector K (rowChannel P K) (columnChannel P K) z w -
        labelVector K (rowChannel P K) (columnChannel P K) z' w|) :
    condEntropy (channelWeight P K)
        (fun p => label (labelVector K (rowChannel P K) (columnChannel P K)) z₀ p.1)
        (fun p => p.2) ≤
      2 * entropyModulus (Fintype.card (A × B)) (2 / sep * errorRate P κ s) +
        s ^ 2 * residualConstant P := by
  obtain ⟨C₂, D₂, hg2, hC, hD⟩ := block_core r hP h b₀ hs0 hs1 hsκ hg
  have hn : (0 : ℝ) < (m + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos m)
  set L := labelVector K (rowChannel P K) (columnChannel P K)
  have hlb := label_block r hP h.channel C₂ D₂ (label L z₀)
  have hν := isLaw_blockLaw r h.channel
  have per : ∀ F : r.Ω → ℕ, ∀ i, condEntropy (blockLaw r K)
      (fun ω => label L z₀ (source r ω.1 i)) (fun ω => (F ω.1, rest i ω.2)) ≤
        entropyModulus (Fintype.card (A × B)) (2 / sep * labelError r K F L i) := fun F i =>
    label_condEntropy P L z₀ hν (fun ω => (F ω.1, rest i ω.2)) (fun ω => source r ω.1 i)
      (fun ω => ω.2 i) hsep0 hsep fun ω hω => source_pos r hP (blockLaw_pos_fst r hω) i
  have e0 : ∀ F : r.Ω → ℕ, ∀ i, 0 ≤ 2 / sep * labelError r K F L i := fun F i =>
    mul_nonneg (div_nonneg zero_le_two hsep0.le)
      (sum_nonneg fun ω _ => mul_nonneg (hν.1 ω) (sum_nonneg fun _ _ => abs_nonneg _))
  have hs2 : 0 ≤ 2 / sep := div_nonneg zero_le_two hsep0.le
  have sC := (sum_le_sum fun i (_ : i ∈ univ) => per C₂ i).trans
    (sum_entropyModulus (Fintype.card (A × B)) _ (e0 C₂)
      (t := 2 / sep * ((m + 1 : ℕ) * errorRate P κ s))
      (by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hC hs2))
  have sD := (sum_le_sum fun i (_ : i ∈ univ) => per D₂ i).trans
    (sum_entropyModulus (Fintype.card (A × B)) _ (e0 D₂)
      (t := 2 / sep * ((m + 1 : ℕ) * errorRate P κ s))
      (by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hD hs2))
  rw [show 2 / sep * (((m + 1 : ℕ) : ℝ) * errorRate P κ s) / ((m + 1 : ℕ) : ℝ) =
    2 / sep * errorRate P κ s by field_simp] at sC sD
  have key : ((m + 1 : ℕ) : ℝ) * condEntropy (channelWeight P K) (fun p => label L z₀ p.1)
      (fun p => p.2) ≤ ((m + 1 : ℕ) : ℝ) *
        (2 * entropyModulus (Fintype.card (A × B)) (2 / sep * errorRate P κ s) +
          s ^ 2 * residualConstant P) := by
    nlinarith
  exact le_of_mul_le_mul_left key hn

end B0184
