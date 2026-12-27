module

public import B0095.LogDeriv
public import B0072.ZetaZeros

@[expose] public section

noncomputable section

namespace B0095

open Complex Set Filter Topology MeasureTheory B0072

def zeroWeight (ρ : ℂ) : ℝ :=
  if 0 < ρ.re ∧ ρ.re < 1 then (analyticOrderNatAt riemannZeta ρ : ℝ) else 0

def pairKernel (u : ℝ) : ℝ := 1 / (1 + u ^ 2)

theorem zeroWeight_nonneg (ρ : ℂ) : 0 ≤ zeroWeight ρ := by
  unfold zeroWeight
  split_ifs <;> positivity

theorem pairKernel_pos (u : ℝ) : 0 < pairKernel u := by
  unfold pairKernel
  positivity

theorem pairKernel_le_one (u : ℝ) : pairKernel u ≤ 1 := by
  unfold pairKernel
  rw [div_le_one (by positivity)]
  nlinarith [sq_nonneg u]

theorem zeroWeight_ne_zero {ρ : ℂ} (h : zeroWeight ρ ≠ 0) :
    riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 := by
  unfold zeroWeight at h
  split_ifs at h with hs
  · refine ⟨?_, hs⟩
    by_contra hne
    apply h
    have hρ1 : ρ ≠ 1 := fun e => by rw [e, one_re] at hs; exact lt_irrefl _ hs.2
    have han : AnalyticAt ℂ riemannZeta ρ :=
      analyticOn_riemannZeta ρ (Set.mem_compl_singleton_iff.mpr hρ1)
    rw [analyticOrderNatAt, (analyticOrderAt_eq_zero.mpr (Or.inr hne))]
    simp
  · exact absurd rfl h

theorem zeroWeight_eq {ρ : ℂ} (h : zeroWeight ρ ≠ 0) :
    zeroWeight ρ = analyticOrderNatAt riemannZeta ρ := by
  have hs := (zeroWeight_ne_zero h).2
  unfold zeroWeight
  simp [hs]

theorem re_eq_half_of_zeroWeight_ne_zero {ρ : ℂ} (h : zeroWeight ρ ≠ 0) : ρ.re = 1 / 2 := by
  obtain ⟨h0, h1, h2⟩ := zeroWeight_ne_zero h
  refine Theorems.riemannHypothesis ρ h0 ?_ ?_
  · rintro ⟨n, hn⟩
    rw [hn] at h1
    simp at h1
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  · rintro rfl
    simp at h2

def windowConstant : ℝ := Classical.choose Selberg.ShortPrimes.exists_window_card_le

theorem windowConstant_nonneg : 0 ≤ windowConstant :=
  (Classical.choose_spec Selberg.ShortPrimes.exists_window_card_le).1

theorem sum_zeroWeight_window (S : Finset ℂ) (τ H : ℝ) (hH : 0 ≤ H)
    (hS : ∀ ρ ∈ S, zeroWeight ρ ≠ 0 → |ρ.im - τ| ≤ 1 / 2 ∧ |ρ.im| ≤ H) :
    ∑ ρ ∈ S, zeroWeight ρ ≤ windowConstant * Real.log (H + 4) := by
  classical
  have hwin := (Classical.choose_spec Selberg.ShortPrimes.exists_window_card_le).2
  set S' := S.filter fun ρ => zeroWeight ρ ≠ 0 with hS'
  let W : Multiset ℂ := ∑ ρ ∈ S', Multiset.replicate (analyticOrderNatAt riemannZeta ρ) ρ
  have hmemS' : ∀ ρ ∈ W, ρ ∈ S' := by
    intro ρ hρ
    obtain ⟨s, hs, hmem⟩ := Multiset.mem_sum.mp hρ
    rw [(Multiset.mem_replicate.mp hmem).2]
    exact hs
  have hWmem : ∀ ρ ∈ W, ρ.re = 1 / 2 ∧ |ρ.im| ≤ H := by
    intro ρ hρ
    have hs' := Finset.mem_filter.mp (hmemS' ρ hρ)
    exact ⟨re_eq_half_of_zeroWeight_ne_zero hs'.2, (hS ρ hs'.1 hs'.2).2⟩
  have hWcount : ∀ ρ, (W.count ρ : ℕ∞) ≤ analyticOrderAt riemannZeta ρ := by
    intro ρ
    have he : W.count ρ = if ρ ∈ S' then analyticOrderNatAt riemannZeta ρ else 0 := by
      simp only [W, Multiset.count_sum', Multiset.count_replicate, Finset.sum_ite_eq']
    rw [he]
    split_ifs
    · by_cases ht : analyticOrderAt riemannZeta ρ = ⊤
      · rw [ht]
        exact le_top
      · rw [analyticOrderNatAt, ENat.natCast_toNat ht]
    · simp
  have hcard := hwin H hH W hWmem hWcount τ
  have hfilt : W.filter (fun ρ => |ρ.im - τ| ≤ 1 / 2) = W := by
    rw [Multiset.filter_eq_self]
    intro ρ hρ
    have hs' := Finset.mem_filter.mp (hmemS' ρ hρ)
    exact (hS ρ hs'.1 hs'.2).1
  have hWcard : (W.card : ℝ) = ∑ ρ ∈ S, zeroWeight ρ := by
    simp only [W, Multiset.card_sum, Multiset.card_replicate]
    push_cast
    rw [Finset.sum_congr rfl fun ρ hρ => (zeroWeight_eq (Finset.mem_filter.mp hρ).2).symm,
      Finset.sum_filter_ne_zero]
  rw [hfilt, hWcard] at hcard
  exact hcard

theorem sum_zeroWeight_mul_le (S : Finset ℂ) (t : ℝ) (N : ℕ) (φ : ℂ → ℝ) (c h : ℕ → ℝ)
    (hc : ∀ j, 0 ≤ c j) (hh : ∀ j, 0 ≤ h j)
    (hφ : ∀ ρ ∈ S, zeroWeight ρ ≠ 0 → 0 ≤ φ ρ ∧ φ ρ ≤ c ⌊|ρ.im - t|⌋₊ ∧
      |ρ.im| ≤ h ⌊|ρ.im - t|⌋₊ ∧ ⌊|ρ.im - t|⌋₊ < N) :
    ∑ ρ ∈ S, zeroWeight ρ * φ ρ ≤
      ∑ j ∈ Finset.range N, 2 * windowConstant * c j * Real.log (h j + 4) := by
  classical
  have hA := windowConstant_nonneg
  set S' := S.filter fun ρ => zeroWeight ρ ≠ 0 with hS'
  have h1 : ∑ ρ ∈ S, zeroWeight ρ * φ ρ = ∑ ρ ∈ S', zeroWeight ρ * φ ρ := by
    rw [hS', Finset.sum_filter_of_ne]
    intro ρ _ hne h0
    exact hne (by rw [h0, zero_mul])
  have hmaps : ∀ ρ ∈ S', ⌊|ρ.im - t|⌋₊ ∈ Finset.range N := by
    intro ρ hρ
    have hs' := Finset.mem_filter.mp hρ
    exact Finset.mem_range.mpr (hφ ρ hs'.1 hs'.2).2.2.2
  rw [h1, ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_le_sum fun j _ => ?_
  set F := S'.filter fun ρ => ⌊|ρ.im - t|⌋₊ = j with hF
  have hFmem : ∀ ρ ∈ F, ρ ∈ S ∧ zeroWeight ρ ≠ 0 ∧ ⌊|ρ.im - t|⌋₊ = j := by
    intro ρ hρ
    have h2 := Finset.mem_filter.mp hρ
    have h3 := Finset.mem_filter.mp h2.1
    exact ⟨h3.1, h3.2, h2.2⟩
  have hle : ∑ ρ ∈ F, zeroWeight ρ * φ ρ ≤ c j * ∑ ρ ∈ F, zeroWeight ρ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ρ hρ => ?_
    obtain ⟨hρS, hw, hj⟩ := hFmem ρ hρ
    have := (hφ ρ hρS hw).2.1
    rw [hj] at this
    nlinarith [zeroWeight_nonneg ρ]
  have hsplit := Finset.sum_filter_add_sum_filter_not F (fun ρ => t ≤ ρ.im) zeroWeight
  have hup : ∑ ρ ∈ F with t ≤ ρ.im, zeroWeight ρ ≤ windowConstant * Real.log (h j + 4) := by
    refine sum_zeroWeight_window _ (t + j + 1 / 2) (h j) (hh j) fun ρ hρ hw => ?_
    obtain ⟨hρF, htρ⟩ := Finset.mem_filter.mp hρ
    obtain ⟨hρS, -, hj⟩ := hFmem ρ hρF
    have hφρ := hφ ρ hρS hw
    rw [hj] at hφρ
    have habs : |ρ.im - t| = ρ.im - t := abs_of_nonneg (by linarith)
    have hfl1 := Nat.floor_le (abs_nonneg (ρ.im - t))
    have hfl2 := Nat.lt_floor_add_one (|ρ.im - t|)
    rw [hj, habs] at hfl1 hfl2
    refine ⟨?_, hφρ.2.2.1⟩
    rw [abs_le]
    constructor <;> linarith
  have hdown : ∑ ρ ∈ F with ¬t ≤ ρ.im, zeroWeight ρ ≤ windowConstant * Real.log (h j + 4) := by
    refine sum_zeroWeight_window _ (t - j - 1 / 2) (h j) (hh j) fun ρ hρ hw => ?_
    obtain ⟨hρF, htρ⟩ := Finset.mem_filter.mp hρ
    obtain ⟨hρS, -, hj⟩ := hFmem ρ hρF
    have hφρ := hφ ρ hρS hw
    rw [hj] at hφρ
    have habs : |ρ.im - t| = t - ρ.im := by rw [abs_sub_comm]; exact abs_of_nonneg (by linarith)
    have hfl1 := Nat.floor_le (abs_nonneg (ρ.im - t))
    have hfl2 := Nat.lt_floor_add_one (|ρ.im - t|)
    rw [hj, habs] at hfl1 hfl2
    refine ⟨?_, hφρ.2.2.1⟩
    rw [abs_le]
    constructor <;> linarith
  have hcj := hc j
  have hlog : 0 ≤ Real.log (h j + 4) := Real.log_nonneg (by linarith [hh j])
  calc ∑ ρ ∈ F, zeroWeight ρ * φ ρ ≤ c j * ∑ ρ ∈ F, zeroWeight ρ := hle
    _ ≤ c j * (2 * (windowConstant * Real.log (h j + 4))) := by
        apply mul_le_mul_of_nonneg_left _ hcj
        linarith
    _ = 2 * windowConstant * c j * Real.log (h j + 4) := by ring

theorem pairKernel_le_rpow {d u : ℝ} (j : ℕ) (hu : 0 ≤ u) (hdu : u ≤ |d|) (hj : (j : ℝ) ≤ |d|) :
    pairKernel d ≤ 2 * (1 + u) ^ (-(3 / 4) : ℝ) * (1 + (j : ℝ)) ^ (-(5 / 4) : ℝ) := by
  have hd0 : 0 ≤ |d| := abs_nonneg d
  have h1 : (1 + |d|) ^ (2 : ℝ) ≤ 2 * (1 + d ^ 2) := by
    rw [Real.rpow_two]
    nlinarith [sq_abs d, sq_nonneg (|d| - 1)]
  have h2 : (1 + u) ^ (3 / 4 : ℝ) * (1 + (j : ℝ)) ^ (5 / 4 : ℝ) ≤ (1 + |d|) ^ (2 : ℝ) := by
    have e : (1 + |d|) ^ (2 : ℝ) = (1 + |d|) ^ (3 / 4 : ℝ) * (1 + |d|) ^ (5 / 4 : ℝ) := by
      rw [← Real.rpow_add (by positivity)]
      norm_num
    rw [e]
    exact mul_le_mul (Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num))
      (Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)) (by positivity)
      (by positivity)
  have hp : 0 < (1 + u) ^ (3 / 4 : ℝ) * (1 + (j : ℝ)) ^ (5 / 4 : ℝ) := by positivity
  rw [pairKernel, Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
    div_le_iff₀ (by positivity)]
  calc 1 ≤ 2 * (1 + d ^ 2) / ((1 + u) ^ (3 / 4 : ℝ) * (1 + (j : ℝ)) ^ (5 / 4 : ℝ)) := by
        rw [le_div_iff₀ hp]
        linarith
    _ = _ := by
        field_simp

def tailConstant : ℝ := ∑' j : ℕ, (1 + (j : ℝ)) ^ (-(9 / 8) : ℝ)

theorem summable_tail : Summable fun j : ℕ => (1 + (j : ℝ)) ^ (-(9 / 8) : ℝ) := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by norm_num :
    (-(9 / 8) : ℝ) < -1))
  refine h.congr fun j => ?_
  push_cast
  ring_nf

theorem tailConstant_nonneg : 0 ≤ tailConstant := tsum_nonneg fun j => by positivity

theorem log_add_le_mul_rpow (a : ℝ) (j : ℕ) (ha : 0 ≤ a) :
    Real.log (a + j + 5) ≤ 9 * Real.log (a + 6) * (1 + (j : ℝ)) ^ (1 / 8 : ℝ) := by
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have h1 : Real.log (a + j + 5) ≤ Real.log (a + 6) + Real.log (1 + j) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have h2 : Real.log (1 + j) ≤ (1 + (j : ℝ)) ^ (1 / 8 : ℝ) / (1 / 8) :=
    Real.log_le_rpow_div (by positivity) (by norm_num)
  have h3 : 1 ≤ Real.log (a + 6) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_d9
    linarith
  have h4 : 1 ≤ (1 + (j : ℝ)) ^ (1 / 8 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  nlinarith

def zeroTailConstant : ℝ := 36 * windowConstant * tailConstant

theorem zeroTailConstant_nonneg : 0 ≤ zeroTailConstant := by
  unfold zeroTailConstant
  have := windowConstant_nonneg
  have := tailConstant_nonneg
  positivity

theorem sum_range_rpow_le (N : ℕ) :
    ∑ j ∈ Finset.range N, (1 + (j : ℝ)) ^ (-(9 / 8) : ℝ) ≤ tailConstant :=
  summable_tail.sum_le_tsum _ fun j _ => by positivity

theorem sum_zeroWeight_pairKernel_le (S : Finset ℂ) (t u : ℝ) (hu : 0 ≤ u)
    (hS : ∀ ρ ∈ S, zeroWeight ρ ≠ 0 → u ≤ |ρ.im - t|) :
    ∑ ρ ∈ S, zeroWeight ρ * pairKernel (t - ρ.im) ≤
      zeroTailConstant * Real.log (|t| + 6) * (1 + u) ^ (-(3 / 4) : ℝ) := by
  set N := S.sup (fun ρ => ⌊|ρ.im - t|⌋₊) + 1
  have hA := windowConstant_nonneg
  have key := sum_zeroWeight_mul_le S t N (fun ρ => pairKernel (t - ρ.im))
    (fun j => 2 * (1 + u) ^ (-(3 / 4) : ℝ) * (1 + (j : ℝ)) ^ (-(5 / 4) : ℝ))
    (fun j => |t| + j + 1) (fun j => by positivity) (fun j => by positivity) ?_
  · refine key.trans ?_
    have hterm : ∀ j ∈ Finset.range N,
        2 * windowConstant * (2 * (1 + u) ^ (-(3 / 4) : ℝ) * (1 + (j : ℝ)) ^ (-(5 / 4) : ℝ)) *
          Real.log (|t| + j + 1 + 4) ≤
        36 * windowConstant * Real.log (|t| + 6) * (1 + u) ^ (-(3 / 4) : ℝ) *
          (1 + (j : ℝ)) ^ (-(9 / 8) : ℝ) := by
      intro j _
      have hl := log_add_le_mul_rpow |t| j (abs_nonneg t)
      have e1 : |t| + j + 1 + 4 = |t| + j + 5 := by ring
      rw [e1]
      have e2 : (1 + (j : ℝ)) ^ (-(5 / 4) : ℝ) * (1 + (j : ℝ)) ^ (1 / 8 : ℝ) =
          (1 + (j : ℝ)) ^ (-(9 / 8) : ℝ) := by
        rw [← Real.rpow_add (by positivity)]
        norm_num
      have hp1 : 0 ≤ (1 + u) ^ (-(3 / 4) : ℝ) := by positivity
      have hp2 : 0 ≤ (1 + (j : ℝ)) ^ (-(5 / 4) : ℝ) := by positivity
      have hl0 : 0 ≤ Real.log (|t| + j + 5) :=
        Real.log_nonneg (by linarith [abs_nonneg t, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
      calc 2 * windowConstant * (2 * (1 + u) ^ (-(3 / 4) : ℝ) * (1 + (j : ℝ)) ^ (-(5 / 4) : ℝ)) *
            Real.log (|t| + j + 5) ≤
          2 * windowConstant * (2 * (1 + u) ^ (-(3 / 4) : ℝ) * (1 + (j : ℝ)) ^ (-(5 / 4) : ℝ)) *
            (9 * Real.log (|t| + 6) * (1 + (j : ℝ)) ^ (1 / 8 : ℝ)) :=
            mul_le_mul_of_nonneg_left hl (by positivity)
        _ = 36 * windowConstant * Real.log (|t| + 6) * (1 + u) ^ (-(3 / 4) : ℝ) *
            ((1 + (j : ℝ)) ^ (-(5 / 4) : ℝ) * (1 + (j : ℝ)) ^ (1 / 8 : ℝ)) := by ring
        _ = _ := by rw [e2]
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    have hl : 0 ≤ Real.log (|t| + 6) := Real.log_nonneg (by linarith [abs_nonneg t])
    calc 36 * windowConstant * Real.log (|t| + 6) * (1 + u) ^ (-(3 / 4) : ℝ) *
          ∑ j ∈ Finset.range N, (1 + (j : ℝ)) ^ (-(9 / 8) : ℝ) ≤
        36 * windowConstant * Real.log (|t| + 6) * (1 + u) ^ (-(3 / 4) : ℝ) * tailConstant :=
          mul_le_mul_of_nonneg_left (sum_range_rpow_le N) (by positivity)
      _ = _ := by unfold zeroTailConstant; ring
  · intro ρ hρ hw
    have hfl1 := Nat.floor_le (abs_nonneg (ρ.im - t))
    have hfl2 := Nat.lt_floor_add_one (|ρ.im - t|)
    refine ⟨(pairKernel_pos _).le, ?_, ?_, ?_⟩
    · exact pairKernel_le_rpow _ hu (by rw [abs_sub_comm t]; exact hS ρ hρ hw)
        (by rw [abs_sub_comm t]; exact hfl1)
    · have := abs_sub_abs_le_abs_sub ρ.im t
      linarith [abs_nonneg t]
    · exact Nat.lt_succ_of_le (Finset.le_sup (f := fun ρ => ⌊|ρ.im - t|⌋₊) hρ)

theorem sum_zeroWeight_pairKernel_le_of_height (S : Finset ℂ) (t u H : ℝ) (hu : 0 ≤ u)
    (hH : 0 ≤ H) (hS : ∀ ρ ∈ S, zeroWeight ρ ≠ 0 → u ≤ |ρ.im - t| ∧ |ρ.im| ≤ H) :
    ∑ ρ ∈ S, zeroWeight ρ * pairKernel (t - ρ.im) ≤
      zeroTailConstant * Real.log (H + 4) * (1 + u) ^ (-(3 / 4) : ℝ) := by
  set N := S.sup (fun ρ => ⌊|ρ.im - t|⌋₊) + 1
  have hA := windowConstant_nonneg
  have key := sum_zeroWeight_mul_le S t N (fun ρ => pairKernel (t - ρ.im))
    (fun j => 2 * (1 + u) ^ (-(3 / 4) : ℝ) * (1 + (j : ℝ)) ^ (-(5 / 4) : ℝ))
    (fun _ => H) (fun j => by positivity) (fun _ => hH) ?_
  · refine key.trans ?_
    have hl : 0 ≤ Real.log (H + 4) := Real.log_nonneg (by linarith)
    have hterm : ∀ j ∈ Finset.range N,
        2 * windowConstant * (2 * (1 + u) ^ (-(3 / 4) : ℝ) * (1 + (j : ℝ)) ^ (-(5 / 4) : ℝ)) *
          Real.log (H + 4) ≤
        36 * windowConstant * Real.log (H + 4) * (1 + u) ^ (-(3 / 4) : ℝ) *
          (1 + (j : ℝ)) ^ (-(9 / 8) : ℝ) := by
      intro j _
      have hj : (1 + (j : ℝ)) ^ (-(5 / 4) : ℝ) ≤ (1 + (j : ℝ)) ^ (-(9 / 8) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
          (by norm_num)
      have hp1 : 0 ≤ (1 + u) ^ (-(3 / 4) : ℝ) := by positivity
      have hp2 : 0 ≤ (1 + (j : ℝ)) ^ (-(5 / 4) : ℝ) := by positivity
      have hp3 : 0 ≤ windowConstant * Real.log (H + 4) * (1 + u) ^ (-(3 / 4) : ℝ) := by
        positivity
      nlinarith
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    calc 36 * windowConstant * Real.log (H + 4) * (1 + u) ^ (-(3 / 4) : ℝ) *
          ∑ j ∈ Finset.range N, (1 + (j : ℝ)) ^ (-(9 / 8) : ℝ) ≤
        36 * windowConstant * Real.log (H + 4) * (1 + u) ^ (-(3 / 4) : ℝ) * tailConstant :=
          mul_le_mul_of_nonneg_left (sum_range_rpow_le N) (by positivity)
      _ = _ := by unfold zeroTailConstant; ring
  · intro ρ hρ hw
    have hfl1 := Nat.floor_le (abs_nonneg (ρ.im - t))
    refine ⟨(pairKernel_pos _).le, ?_, (hS ρ hρ hw).2, ?_⟩
    · exact pairKernel_le_rpow _ hu (by rw [abs_sub_comm t]; exact (hS ρ hρ hw).1)
        (by rw [abs_sub_comm t]; exact hfl1)
    · exact Nat.lt_succ_of_le (Finset.le_sup (f := fun ρ => ⌊|ρ.im - t|⌋₊) hρ)

def zeroTerm (x t : ℝ) (ρ : ℂ) : ℂ :=
  (zeroWeight ρ : ℂ) * (x : ℂ) ^ ((ρ.im : ℂ) * I) * (pairKernel (t - ρ.im) : ℂ)

theorem norm_zeroTerm {x : ℝ} (hx : 0 < x) (t : ℝ) (ρ : ℂ) :
    ‖zeroTerm x t ρ‖ = zeroWeight ρ * pairKernel (t - ρ.im) := by
  rw [zeroTerm, norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hx, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg (zeroWeight_nonneg ρ),
    Real.norm_of_nonneg (pairKernel_pos _).le]
  simp

theorem summable_zeroWeight_pairKernel (t : ℝ) :
    Summable fun ρ : ℂ => zeroWeight ρ * pairKernel (t - ρ.im) :=
  summable_of_sum_le (fun ρ => mul_nonneg (zeroWeight_nonneg ρ) (pairKernel_pos _).le)
    fun S => sum_zeroWeight_pairKernel_le S t 0 le_rfl fun _ _ _ => abs_nonneg _

theorem summable_zeroTerm {x : ℝ} (hx : 0 < x) (t : ℝ) : Summable (zeroTerm x t) :=
  Summable.of_norm_bounded (summable_zeroWeight_pairKernel t) fun ρ =>
    (norm_zeroTerm hx t ρ).le

def zeroSum (x t : ℝ) : ℂ := ∑' ρ : ℂ, zeroTerm x t ρ

def zeroSumTrunc (T x t : ℝ) : ℂ := ∑ ρ ∈ (zetaZeros_finite T).toFinset, zeroTerm x t ρ

theorem norm_zeroSum_sub_sum_le {x : ℝ} (hx : 0 < x) (t u : ℝ) (hu : 0 ≤ u) (F : Finset ℂ)
    (hF : ∀ ρ, zeroWeight ρ ≠ 0 → ρ ∉ F → u ≤ |ρ.im - t|) :
    ‖zeroSum x t - ∑ ρ ∈ F, zeroTerm x t ρ‖ ≤
      zeroTailConstant * Real.log (|t| + 6) * (1 + u) ^ (-(3 / 4) : ℝ) := by
  classical
  have hs := summable_zeroTerm hx t
  have hsplit : zeroSum x t - ∑ ρ ∈ F, zeroTerm x t ρ =
      ∑' ρ, Set.indicator (↑F)ᶜ (zeroTerm x t) ρ := by
    have h1 : ∑' ρ, Set.indicator (↑F) (zeroTerm x t) ρ = ∑ ρ ∈ F, zeroTerm x t ρ :=
      (tsum_eq_sum fun ρ hρ => Set.indicator_of_notMem (by simpa using hρ) _).trans
        (Finset.sum_congr rfl fun ρ hρ => Set.indicator_of_mem (by simpa using hρ) _)
    rw [zeroSum, ← h1, ← hs.tsum_sub (hs.indicator _)]
    refine tsum_congr fun ρ => ?_
    by_cases h : ρ ∈ (↑F : Set ℂ)
    · rw [Set.indicator_of_mem h, Set.indicator_of_notMem (by simpa using h), sub_self]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_mem (by simpa using h), sub_zero]
  rw [hsplit]
  have hsn : Summable fun ρ => ‖Set.indicator (↑F)ᶜ (zeroTerm x t) ρ‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun ρ => by
        rw [norm_indicator_eq_indicator_norm]
        exact (Set.indicator_le_self' fun _ _ => norm_nonneg _) ρ)
      hs.norm
  refine (norm_tsum_le_tsum_norm hsn).trans ?_
  refine Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) fun S => ?_
  have hle : ∀ ρ ∈ S, ‖Set.indicator (↑F)ᶜ (zeroTerm x t) ρ‖ ≤
      Set.indicator (↑F)ᶜ (fun ρ => zeroWeight ρ * pairKernel (t - ρ.im)) ρ := by
    intro ρ _
    by_cases h : ρ ∈ (↑F : Set ℂ)ᶜ
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, norm_zeroTerm hx]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, norm_zero]
  refine (Finset.sum_le_sum hle).trans ?_
  rw [← Finset.sum_filter_add_sum_filter_not S (fun ρ => ρ ∈ (↑F : Set ℂ)ᶜ)]
  have h0 : ∑ ρ ∈ S with ¬ρ ∈ (↑F : Set ℂ)ᶜ,
      Set.indicator (↑F)ᶜ (fun ρ => zeroWeight ρ * pairKernel (t - ρ.im)) ρ = 0 :=
    Finset.sum_eq_zero fun ρ hρ => Set.indicator_of_notMem (Finset.mem_filter.mp hρ).2 _
  rw [h0, add_zero]
  rw [Finset.sum_congr rfl fun ρ hρ => Set.indicator_of_mem (Finset.mem_filter.mp hρ).2 _]
  refine sum_zeroWeight_pairKernel_le _ t u hu fun ρ hρ hw => ?_
  have h := (Finset.mem_filter.mp hρ).2
  exact hF ρ hw (by simpa using h)

theorem norm_sum_zeroTerm_le {x : ℝ} (hx : 0 < x) (t u H : ℝ) (hu : 0 ≤ u) (hH : 0 ≤ H)
    (F : Finset ℂ) (hF : ∀ ρ ∈ F, zeroWeight ρ ≠ 0 → u ≤ |ρ.im - t| ∧ |ρ.im| ≤ H) :
    ‖∑ ρ ∈ F, zeroTerm x t ρ‖ ≤
      zeroTailConstant * Real.log (H + 4) * (1 + u) ^ (-(3 / 4) : ℝ) := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_zeroTerm hx]
  exact sum_zeroWeight_pairKernel_le_of_height F t u H hu hH hF

theorem pairKernel_sub_le {t γ M : ℝ} (ht : |t| ≤ M) :
    pairKernel (t - γ) ≤ 2 * (1 + M ^ 2) * pairKernel γ := by
  unfold pairKernel
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : t ^ 2 ≤ M ^ 2 := by
    have := abs_nonneg t
    nlinarith [sq_abs t]
  have h2 : γ ^ 2 ≤ 2 * t ^ 2 + 2 * (t - γ) ^ 2 := by nlinarith [sq_nonneg (t + (t - γ))]
  nlinarith [mul_nonneg (sq_nonneg M) (sq_nonneg (t - γ))]

theorem continuous_zeroSum {x : ℝ} (hx : 0 < x) : Continuous (zeroSum x) := by
  refine continuous_iff_continuousAt.mpr fun t₀ => ?_
  set M := |t₀| + 1
  have hcont : ContinuousOn (zeroSum x) (Icc (-M) M) := by
    refine continuousOn_tsum (u := fun ρ => 2 * (1 + M ^ 2) *
      (zeroWeight ρ * pairKernel (0 - ρ.im))) (fun ρ => ?_)
      ((summable_zeroWeight_pairKernel 0).mul_left _) fun ρ t ht => ?_
    · unfold zeroTerm pairKernel
      refine Continuous.continuousOn ?_
      refine continuous_const.mul (continuous_ofReal.comp
        (continuous_const.div (by fun_prop) fun t => by positivity))
    · rw [norm_zeroTerm hx]
      have h := pairKernel_sub_le (γ := ρ.im) (abs_le.mpr ⟨ht.1, ht.2⟩)
      rw [zero_sub, show pairKernel (-ρ.im) = pairKernel ρ.im by simp [pairKernel]]
      have := zeroWeight_nonneg ρ
      nlinarith
  exact hcont.continuousAt (Icc_mem_nhds (by linarith [neg_abs_le t₀])
    (by linarith [le_abs_self t₀]))

theorem continuous_zeroSumTrunc (T : ℝ) {x : ℝ} : Continuous (zeroSumTrunc T x) := by
  unfold zeroSumTrunc zeroTerm pairKernel
  refine continuous_finsetSum _ fun ρ _ => ?_
  exact continuous_const.mul (continuous_ofReal.comp
    (continuous_const.div (by fun_prop) fun t => by positivity))

theorem zeroWeight_ne_zero_of_mem {T : ℝ} {ρ : ℂ} (h : ρ ∈ zetaZeros T) :
    analyticOrderNatAt riemannZeta ρ = zeroWeight ρ := by
  obtain ⟨hr1, hr2⟩ := re_pos_of_riemannZeta_eq_zero h.1 h.2.1.ne'
  unfold zeroWeight
  simp [hr1, hr2]

theorem mem_zetaZeros_of_zeroWeight_ne_zero {T : ℝ} {ρ : ℂ} (hw : zeroWeight ρ ≠ 0)
    (h1 : 0 < ρ.im) (h2 : ρ.im ≤ T) : ρ ∈ zetaZeros T := by
  obtain ⟨h0, -, -⟩ := zeroWeight_ne_zero hw
  exact ⟨h0, h1, h2⟩

def truncationBound (T t : ℝ) : ℝ :=
  zeroTailConstant * Real.log (T + 6) *
    ((1 + |t|) ^ (-(3 / 4) : ℝ) + (1 + |t - T|) ^ (-(3 / 4) : ℝ))

theorem norm_zeroSumTrunc_sub_le {x : ℝ} (hx : 0 < x) {T : ℝ} (hT : 0 < T) (t : ℝ) :
    ‖zeroSumTrunc T x t - Set.indicator (Icc 0 T) (zeroSum x) t‖ ≤ truncationBound T t := by
  have hC := zeroTailConstant_nonneg
  have hp1 : 0 ≤ (1 + |t|) ^ (-(3 / 4) : ℝ) := by positivity
  have hp2 : 0 ≤ (1 + |t - T|) ^ (-(3 / 4) : ℝ) := by positivity
  have hL : 0 ≤ Real.log (T + 6) := Real.log_nonneg (by linarith)
  by_cases ht : t ∈ Icc 0 T
  · rw [Set.indicator_of_mem ht, norm_sub_rev]
    set u := min t (T - t)
    have hu : 0 ≤ u := le_min ht.1 (by linarith [ht.2])
    have h := norm_zeroSum_sub_sum_le hx t u hu (zetaZeros_finite T).toFinset ?_
    · refine (h.trans ?_)
      unfold truncationBound
      have hlog : Real.log (|t| + 6) ≤ Real.log (T + 6) := by
        rw [abs_of_nonneg ht.1]
        exact Real.log_le_log (by linarith [ht.1]) (by linarith [ht.2])
      have hmin : (1 + u) ^ (-(3 / 4) : ℝ) ≤
          (1 + |t|) ^ (-(3 / 4) : ℝ) + (1 + |t - T|) ^ (-(3 / 4) : ℝ) := by
        rcases min_choice t (T - t) with hm | hm
        · have : u = |t| := by rw [show u = min t (T - t) from rfl, hm, abs_of_nonneg ht.1]
          rw [this]
          linarith
        · have : u = |t - T| := by
            rw [show u = min t (T - t) from rfl, hm, abs_sub_comm,
              abs_of_nonneg (by linarith [ht.2])]
          rw [this]
          linarith
      have hp : 0 ≤ (1 + u) ^ (-(3 / 4) : ℝ) := by positivity
      have hlog0 : 0 ≤ Real.log (|t| + 6) := Real.log_nonneg (by linarith [abs_nonneg t])
      calc zeroTailConstant * Real.log (|t| + 6) * (1 + u) ^ (-(3 / 4) : ℝ) ≤
          zeroTailConstant * Real.log (T + 6) * (1 + u) ^ (-(3 / 4) : ℝ) := by gcongr
        _ ≤ _ := by gcongr
    · intro ρ hw hnot
      have hnot' : ¬(0 < ρ.im ∧ ρ.im ≤ T) := fun h =>
        hnot ((Set.Finite.mem_toFinset _).mpr (mem_zetaZeros_of_zeroWeight_ne_zero hw h.1 h.2))
      rcases not_and_or.mp hnot' with h | h
      · push Not at h
        have : u ≤ t := min_le_left _ _
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        linarith
      · push Not at h
        have : u ≤ T - t := min_le_right _ _
        rw [abs_of_nonneg (by linarith)]
        linarith
  · rw [Set.indicator_of_notMem ht, sub_zero]
    rcases not_and_or.mp ht with h | h
    · push Not at h
      have hb := norm_sum_zeroTerm_le hx t (-t) T (by linarith) hT.le
        (zetaZeros_finite T).toFinset fun ρ hρ _ => by
          have hm := (Set.Finite.mem_toFinset _).mp hρ
          refine ⟨?_, ?_⟩
          · rw [abs_of_nonneg (by linarith [hm.2.1])]
            linarith [hm.2.1]
          · rw [abs_of_nonneg hm.2.1.le]
            exact hm.2.2
      have e : (1 + -t) ^ (-(3 / 4) : ℝ) = (1 + |t|) ^ (-(3 / 4) : ℝ) := by
        rw [abs_of_neg h]
      rw [e] at hb
      refine hb.trans ?_
      unfold truncationBound
      have hlog : zeroTailConstant * Real.log (T + 4) ≤ zeroTailConstant * Real.log (T + 6) :=
        mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) (by linarith)) hC
      exact mul_le_mul hlog (le_add_of_nonneg_right hp2) hp1 (by positivity)
    · push Not at h
      have hb := norm_sum_zeroTerm_le hx t (t - T) T (by linarith) hT.le
        (zetaZeros_finite T).toFinset fun ρ hρ _ => by
          have hm := (Set.Finite.mem_toFinset _).mp hρ
          refine ⟨?_, ?_⟩
          · rw [abs_sub_comm, abs_of_nonneg (by linarith [hm.2.2])]
            linarith [hm.2.2]
          · rw [abs_of_nonneg hm.2.1.le]
            exact hm.2.2
      have e : (1 + (t - T)) ^ (-(3 / 4) : ℝ) = (1 + |t - T|) ^ (-(3 / 4) : ℝ) := by
        rw [abs_of_nonneg (by linarith)]
      rw [e] at hb
      refine hb.trans ?_
      unfold truncationBound
      have hlog : zeroTailConstant * Real.log (T + 4) ≤ zeroTailConstant * Real.log (T + 6) :=
        mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) (by linarith)) hC
      exact mul_le_mul hlog (le_add_of_nonneg_left hp1) hp2 (by positivity)

end B0095
