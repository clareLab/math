module

public import B0198.Moment.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Floor.Semiring

public section

namespace B0198.Moment

open Filter Topology

theorem tendsto_bOf : Tendsto (fun X : ℕ => bOf X) atTop atTop :=
  Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

theorem eventually_rpow_le_linear (A A₀ γ : ℝ) (hγ : 0 < γ) :
    ∀ᶠ b : ℝ in atTop, A * b ^ (1/5 : ℝ) + A₀ ≤ γ * b := by
  have h1 := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 4/5)).eventually
    (gt_mem_nhds (show (0 : ℝ) < γ / (2 * (|A| + 1)) by positivity))
  filter_upwards [h1, eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (2 * |A₀| / γ)]
    with b hb hb1 hb2
  have hbpos : 0 < b := by linarith
  have e : b ^ (1/5 : ℝ) = b * b ^ (-(4/5) : ℝ) := by
    rw [show (1/5 : ℝ) = 1 + (-(4/5)) by norm_num, Real.rpow_add hbpos, Real.rpow_one]
  have hc : |A| * (γ / (2 * (|A| + 1))) ≤ γ / 2 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith [abs_nonneg A]
  have h3 : A * b ^ (1/5 : ℝ) ≤ γ * b / 2 := by
    rw [e]
    have hpow : 0 ≤ b ^ (-(4/5) : ℝ) := Real.rpow_nonneg hbpos.le _
    calc A * (b * b ^ (-(4/5) : ℝ)) ≤ |A| * (b * b ^ (-(4/5) : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_abs_self A) (mul_nonneg hbpos.le hpow)
      _ ≤ |A| * (b * (γ / (2 * (|A| + 1)))) := by
          gcongr
      _ = b * (|A| * (γ / (2 * (|A| + 1)))) := by ring
      _ ≤ b * (γ / 2) := mul_le_mul_of_nonneg_left hc hbpos.le
      _ = γ * b / 2 := by ring
  have h4 : A₀ ≤ γ * b / 2 := by
    have := (div_le_iff₀ hγ).1 hb2
    linarith [le_abs_self A₀]
  linarith

theorem eventually_caseB_le (q μ σ k : ℕ) (hq : 1 ≤ q) (hμ : 1 ≤ μ) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ b : ℝ in atTop, ∀ ns W n : ℕ, (ns : ℝ) ≤ b ^ (1/10 : ℝ) →
      (W : ℝ) ≤ k * b ^ (1/5 : ℝ) → δ * b ≤ n →
        2 * ((μ : ℝ) ^ (σ * (W + 1)) * ((q : ℝ) ^ (ns + 1) * (1 - 1 / q) ^ n)) ≤ 1 := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hμ0 : (0 : ℝ) < μ := by exact_mod_cast hμ
  have lq := Real.log_nonneg (show (1 : ℝ) ≤ q by exact_mod_cast hq)
  have lμ := Real.log_nonneg (show (1 : ℝ) ≤ μ by exact_mod_cast hμ)
  filter_upwards [eventually_rpow_le_linear (Real.log q + σ * k * Real.log μ)
    (Real.log q + σ * Real.log μ + Real.log 2) (δ / q) (div_pos hδ hq0),
    eventually_ge_atTop (1 : ℝ)] with b hb hb1 ns W n hns hW hn
  have hb5 : b ^ (1/10 : ℝ) ≤ b ^ (1/5 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hb1 (by norm_num)
  have e1 : (μ : ℝ) ^ (σ * (W + 1)) = Real.exp ((σ * (W + 1) : ℕ) * Real.log μ) := by
    rw [Real.exp_nat_mul, Real.exp_log hμ0]
  have e2 : (q : ℝ) ^ (ns + 1) = Real.exp ((ns + 1 : ℕ) * Real.log q) := by
    rw [Real.exp_nat_mul, Real.exp_log hq0]
  have e3 : (1 - 1 / (q : ℝ)) ^ n ≤ Real.exp (n * (-(1 / q))) := by
    rw [Real.exp_nat_mul]
    have h0 : 0 ≤ 1 - 1 / (q : ℝ) := by
      rw [sub_nonneg, div_le_one hq0]
      exact_mod_cast hq
    have h1 : 1 - 1 / (q : ℝ) ≤ Real.exp (-(1 / q)) := by
      have := Real.add_one_le_exp (-(1 / (q : ℝ)))
      linarith
    exact pow_le_pow_left₀ h0 h1 n
  have hW' : ((W : ℝ) + 1) * Real.log μ ≤ (k * b ^ (1/5 : ℝ) + 1) * Real.log μ :=
    mul_le_mul_of_nonneg_right (by linarith) lμ
  have hns' : ((ns : ℝ) + 1) * Real.log q ≤ (b ^ (1/5 : ℝ) + 1) * Real.log q :=
    mul_le_mul_of_nonneg_right (by linarith) lq
  have hn' : δ / q * b ≤ (n : ℝ) * (1 / q) := by
    rw [div_mul_eq_mul_div, mul_one_div]
    gcongr
  have hσ := mul_le_mul_of_nonneg_left hW' (Nat.cast_nonneg σ : (0 : ℝ) ≤ σ)
  calc 2 * ((μ : ℝ) ^ (σ * (W + 1)) * ((q : ℝ) ^ (ns + 1) * (1 - 1 / q) ^ n))
      ≤ Real.exp (Real.log 2) * (Real.exp ((σ * (W + 1) : ℕ) * Real.log μ) *
          (Real.exp ((ns + 1 : ℕ) * Real.log q) * Real.exp (n * (-(1 / q))))) := by
        rw [Real.exp_log two_pos, ← e1, ← e2]
        gcongr
    _ = Real.exp (Real.log 2 + (σ * (W + 1) : ℕ) * Real.log μ +
          (ns + 1 : ℕ) * Real.log q + n * (-(1 / q))) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_add]
        ring
    _ ≤ Real.exp 0 := by
        apply Real.exp_le_exp.2
        push_cast
        linarith
    _ = 1 := Real.exp_zero

open scoped Classical in
theorem ncard_near_le {ι : Type} (s : Set ι) (hs : s.Finite) (ll : ι → ℝ) (w Dstar β : ℝ)
    (hw : 0 < w) (hwin : ∀ t : ℝ, ({p ∈ s | t ≤ ll p ∧ ll p ≤ t + w}.ncard : ℝ) ≤ β) (x : ℝ) :
    ({p ∈ s | |x - ll p| < Dstar}.ncard : ℝ) ≤ ((⌈2 * Dstar / w⌉₊ + 1 : ℕ) : ℝ) * β := by
  set k := ⌈2 * Dstar / w⌉₊ + 1
  have hT : {p ∈ s | |x - ll p| < Dstar}.Finite := hs.subset fun p hp => hp.1
  set T := hT.toFinset
  let n : ι → ℕ := fun p => ⌊(ll p - x + Dstar) / w⌋₊
  have hmaps : ∀ p ∈ T, n p ∈ Finset.range k := by
    intro p hp
    rw [hT.mem_toFinset] at hp
    have h1 := abs_lt.1 hp.2
    rw [Finset.mem_range]
    have : n p ≤ ⌈2 * Dstar / w⌉₊ :=
      (Nat.floor_le_ceil _).trans (Nat.ceil_mono (by gcongr; linarith))
    omega
  have hfib : ∀ j ∈ Finset.range k, ((T.filter fun p => n p = j).card : ℝ) ≤ β := by
    intro j _
    refine le_trans ?_ (hwin (x - Dstar + j * w))
    have hsub : (↑(T.filter fun p => n p = j) : Set ι) ⊆
        {p ∈ s | x - Dstar + j * w ≤ ll p ∧ ll p ≤ x - Dstar + j * w + w} := by
      intro p hp
      rw [Finset.coe_filter, Set.mem_ofPred_eq, hT.mem_toFinset] at hp
      obtain ⟨⟨hps, hpx⟩, hpj⟩ := hp
      have h1 := abs_lt.1 hpx
      have hv : 0 ≤ (ll p - x + Dstar) / w := div_nonneg (by linarith) hw.le
      have hfl := Nat.floor_le hv
      have hlt := Nat.lt_floor_add_one ((ll p - x + Dstar) / w)
      have hpj' : ⌊(ll p - x + Dstar) / w⌋₊ = j := hpj
      rw [hpj'] at hfl hlt
      rw [le_div_iff₀ hw] at hfl
      rw [div_lt_iff₀ hw] at hlt
      exact ⟨hps, by linarith, by linarith⟩
    have := Set.ncard_le_ncard hsub (hs.subset fun p hp => hp.1)
    rw [Set.ncard_coe_finset] at this
    exact_mod_cast this
  have hcard : T.card = ∑ j ∈ Finset.range k, (T.filter fun p => n p = j).card :=
    Finset.card_eq_sum_card_fiberwise hmaps
  rw [Set.ncard_eq_toFinset_card _ hT, hcard]
  push_cast
  calc _ ≤ ∑ _j ∈ Finset.range k, β := Finset.sum_le_sum hfib
    _ = (k : ℝ) * β := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end B0198.Moment
