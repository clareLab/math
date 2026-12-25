module

public import B0128.Cut.Bound
public import B0128.Cut.Threshold
public import B0128.Flow.Duality
public import B0128.Metric.Bourgain

@[expose] public section

universe u

namespace B0128

open B0082 hiding Network
open B0073 hiding Network
open B0082.Network B0073.Network

open scoped ENNReal

theorem subsetMean_sub_mul {V : Type*} [DecidableEq V] (T : Finset V) (p κ : ℝ)
    (g h : Finset V → ℝ) :
    subsetMean T p (fun A => g A - κ * h A) = subsetMean T p g - κ * subsetMean T p h := by
  unfold subsetMean
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun A _ => by ring

theorem subsetMean_sum {V ι : Type*} [DecidableEq V] (T : Finset V) (p : ℝ) (s : Finset ι)
    (g : ι → Finset V → ℝ) :
    subsetMean T p (fun A => ∑ i ∈ s, g i A) = ∑ i ∈ s, subsetMean T p (g i) := by
  unfold subsetMean
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

theorem subsetMean_le_const {V : Type*} [DecidableEq V] {T : Finset V} {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) {g : Finset V → ℝ} {D : ℝ} (hg : ∀ A, g A ≤ D) : subsetMean T p g ≤ D := by
  unfold subsetMean
  calc ∑ A ∈ T.powerset, subsetWeight T p A * g A ≤ ∑ A ∈ T.powerset, subsetWeight T p A * D :=
        Finset.sum_le_sum fun A _ => mul_le_mul_of_nonneg_left (hg A)
          (subsetWeight_nonneg hp0 hp1 A)
    _ = D := by rw [← Finset.sum_mul, sum_subsetWeight, one_mul]

namespace Network

variable (N : Network)

theorem src_mem_terminals (i : N.S) : N.src i ∈ N.terminals :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

theorem snk_mem_terminals (i : N.S) : N.snk i ∈ N.terminals :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

theorem exists_cut_of_not_flow {r : ℝ} (hr : 0 ≤ r) (hno : ¬ ∃ f, N.IsMulticommodityFlow r f) :
    ∃ A : Finset N.V, (N.cutCapacity A : ℝ) <
      20 * (Nat.log 2 N.terminals.card + 1) * r * N.separatedSessions A := by
  classical
  obtain ⟨⟨i₀⟩, d, hnn, h0, hs, ht, hstar⟩ := N.exists_pseudometric_of_not_flow hr hno
  set T := N.terminals with hT
  set q := Nat.log 2 T.card + 1 with hq
  set D := ∑ e, (N.cap e : ℝ) * d (N.ends e).1 (N.ends e).2 with hD
  set R := ∑ i, d (N.src i) (N.snk i) with hR
  set κ : ℝ := 20 * (q : ℝ) with hκ
  let X : Finset N.V → ℝ := fun A =>
    ∑ e, (N.cap e : ℝ) * |setDist d A (N.ends e).1 - setDist d A (N.ends e).2|
  let Y : Finset N.V → ℝ := fun A => ∑ i, |setDist d A (N.src i) - setDist d A (N.snk i)|
  have hp : ∀ k : ℕ, (0 : ℝ) ≤ 1 / 2 ^ (k + 2) ∧ (1 : ℝ) / 2 ^ (k + 2) ≤ 1 := fun k =>
    ⟨by positivity, by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)⟩
  have hX : ∀ k : ℕ, subsetMean T (1 / 2 ^ (k + 2)) X ≤ D := fun k =>
    subsetMean_le_const (hp k).1 (hp k).2 fun A => Finset.sum_le_sum fun e _ =>
      mul_le_mul_of_nonneg_left (abs_setDist_sub_le hnn hs ht A _ _) (Nat.cast_nonneg _)
  have hY : R / 20 ≤ ∑ k ∈ Finset.range q, subsetMean T (1 / 2 ^ (k + 2)) Y := by
    have e1 : ∀ k : ℕ, subsetMean T (1 / 2 ^ (k + 2)) Y = ∑ i, subsetMean T (1 / 2 ^ (k + 2))
        (fun A => |setDist d A (N.src i) - setDist d A (N.snk i)|) := fun k =>
      subsetMean_sum T _ Finset.univ _
    simp only [e1]
    rw [Finset.sum_comm, hR, Finset.sum_div]
    exact Finset.sum_le_sum fun i _ =>
      sum_subsetMean_ge hnn h0 hs ht (N.src_mem_terminals i) (N.snk_mem_terminals i)
  have hq0 : (0 : ℝ) < q := by
    rw [hq]
    positivity
  have hneg : ∑ k ∈ Finset.range q, subsetMean T (1 / 2 ^ (k + 2))
      (fun A => X A - κ * r * Y A) < ∑ k ∈ Finset.range q, (0 : ℝ) := by
    simp only [subsetMean_sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const_zero]
    have h1 : ∑ k ∈ Finset.range q, subsetMean T (1 / 2 ^ (k + 2)) X ≤ q * D := by
      have := Finset.sum_le_sum fun k (_ : k ∈ Finset.range q) => hX k
      rwa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
    have hκr : 0 ≤ κ * r := mul_nonneg (by positivity) hr
    have h2 : κ * r * (R / 20) ≤
        κ * r * ∑ k ∈ Finset.range q, subsetMean T (1 / 2 ^ (k + 2)) Y :=
      mul_le_mul_of_nonneg_left hY hκr
    have h3 : κ * r * (R / 20) = q * (r * R) := by
      rw [hκ]
      ring
    have h4 : q * D < q * (r * R) := mul_lt_mul_of_pos_left hstar hq0
    linarith
  obtain ⟨k, _, hk⟩ := Finset.exists_lt_of_sum_lt hneg
  have hk' : subsetMean T (1 / 2 ^ (k + 2)) (fun A => X A - κ * r * Y A) <
      ∑ A ∈ T.powerset, (0 : ℝ) := by
    rw [Finset.sum_const_zero]
    exact hk
  obtain ⟨A, _, hA⟩ := Finset.exists_lt_of_sum_lt hk'
  beta_reduce at hA
  have hXY : X A < κ * r * Y A := by
    by_contra hc
    push Not at hc
    have := mul_nonneg (subsetWeight_nonneg (T := T) (hp k).1 (hp k).2 A) (sub_nonneg.2 hc)
    linarith
  obtain ⟨B, hB⟩ := N.exists_cut_of_lt (setDist d A) (κ * r) hXY
  refine ⟨B, ?_⟩
  have : κ = 20 * ((Nat.log 2 N.terminals.card : ℝ) + 1) := by
    rw [hκ, hq, Nat.cast_add, Nat.cast_one]
  rw [this] at hB
  exact hB

theorem flow_cut_gap : ∀ (N : Network) (r : ℝ), 0 ≤ r → (¬ ∃ f, N.IsMulticommodityFlow r f) →
    ∃ A : Finset N.V, (N.cutCapacity A : ℝ) <
      20 * (Nat.log 2 N.terminals.card + 1) * r * N.separatedSessions A :=
  fun N _ hr hno => N.exists_cut_of_not_flow hr hno

theorem linearCertificateRate_le_flow (K : Type*) [Field K] :
    N.linearCertificateRate K ≤
      ENNReal.ofReal (20 * (Nat.log 2 N.terminals.card + 1)) * N.fractionalFlowRate := by
  set κ : ℝ := 20 * (Nat.log 2 N.terminals.card + 1) with hκ
  have hκ0 : 0 < κ := by positivity
  by_cases htop : N.fractionalFlowRate = ⊤
  · rw [htop, ENNReal.mul_top (by simpa using hκ0)]
    exact le_top
  set F := N.fractionalFlowRate.toReal with hF
  have hF0 : 0 ≤ F := ENNReal.toReal_nonneg
  have hFeq : N.fractionalFlowRate = ENNReal.ofReal F := (ENNReal.ofReal_toReal htop).symm
  have hnoflow : ∀ r : ℝ, F < r → ¬ ∃ f, N.IsMulticommodityFlow r f := by
    rintro r hr ⟨f, hf⟩
    have h1 : ENNReal.ofReal r ≤ N.fractionalFlowRate :=
      le_iSup_of_le r (le_iSup_of_le (hF0.trans hr.le) (le_iSup_of_le ⟨f, hf⟩ le_rfl))
    rw [hFeq, ENNReal.ofReal_le_ofReal_iff hF0] at h1
    linarith
  refine iSup_le fun k => iSup_le fun n => iSup_le fun hn => iSup_le fun hc => ?_
  obtain ⟨C⟩ := hc
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hlt : ∀ r : ℝ, F < r → (k : ℝ) / n < κ * r := by
    intro r hr
    obtain ⟨B, hB⟩ := N.exists_cut_of_not_flow (hF0.trans hr.le) (hnoflow r hr)
    have hD := LinearCertificate.cut_bound C B
    have hD' : (k : ℝ) * N.separatedSessions B ≤ n * N.cutCapacity B := by exact_mod_cast hD
    have hsep : (0 : ℝ) < N.separatedSessions B := by
      by_contra h0
      push Not at h0
      have h00 : (N.separatedSessions B : ℝ) = 0 := le_antisymm h0 (Nat.cast_nonneg _)
      rw [h00, mul_zero] at hB
      exact absurd hB (not_lt.2 (Nat.cast_nonneg _))
    rw [div_lt_iff₀ hnr]
    have h1 : (k : ℝ) * N.separatedSessions B < κ * r * n * N.separatedSessions B := by
      calc (k : ℝ) * N.separatedSessions B ≤ n * N.cutCapacity B := hD'
        _ < n * (κ * r * N.separatedSessions B) := mul_lt_mul_of_pos_left hB hnr
        _ = κ * r * n * N.separatedSessions B := by ring
    exact lt_of_mul_lt_mul_right h1 hsep.le
  have hle : (k : ℝ) / n ≤ κ * F := by
    by_contra hc
    push Not at hc
    have h1 := hlt ((k / n) / κ) (by rw [lt_div_iff₀ hκ0]; linarith)
    have e : κ * ((k : ℝ) / n / κ) = (k : ℝ) / n := by field_simp
    rw [e] at h1
    exact lt_irrefl _ h1
  calc (k : ℝ≥0∞) / n = ENNReal.ofReal ((k : ℝ) / n) := by
        rw [ENNReal.ofReal_div_of_pos hnr, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (κ * F) := ENNReal.ofReal_le_ofReal hle
    _ = ENNReal.ofReal κ * N.fractionalFlowRate := by rw [ENNReal.ofReal_mul hκ0.le, hFeq]

theorem linearCertificateRate_le_flow_card (K : Type*) [Field K] :
    N.linearCertificateRate K ≤
      ENNReal.ofReal (20 * (Nat.log 2 (Fintype.card N.V) + 1)) * N.fractionalFlowRate := by
  refine (N.linearCertificateRate_le_flow K).trans (mul_le_mul' ?_ le_rfl)
  apply ENNReal.ofReal_le_ofReal
  have h1 : N.terminals.card ≤ Fintype.card N.V := Finset.card_le_univ _
  have h2 : Nat.log 2 N.terminals.card ≤ Nat.log 2 (Fintype.card N.V) := Nat.log_mono_right h1
  have h3 : (Nat.log 2 N.terminals.card : ℝ) ≤ Nat.log 2 (Fintype.card N.V) := by exact_mod_cast h2
  linarith

end Network

end B0128
