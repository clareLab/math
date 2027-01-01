module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Algebra.Module.Multilinear.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

namespace B0206.Polynomial

open Finset Filter Topology

section Algebraic

variable {W W' W'' : Type*} [AddCommGroup W] [Module ℝ W] [AddCommGroup W'] [Module ℝ W']
  [AddCommGroup W''] [Module ℝ W'']

def IsPolynomialCurve (d : ℕ) (f : ℝ → W) : Prop :=
  ∃ c : ℕ → W, ∀ t, f t = ∑ k ∈ range (d + 1), t ^ k • c k

theorem isPolynomialCurve_monomial {d n : ℕ} (hn : n ≤ d) (v : W) :
    IsPolynomialCurve d (fun t : ℝ => t ^ n • v) := by
  refine ⟨fun k => if k = n then v else 0, fun t => ?_⟩
  have hmem : n ∈ range (d + 1) := Finset.mem_range.2 (by omega)
  simp only [smul_ite, smul_zero, Finset.sum_ite_eq' (range (d + 1)) n, hmem, ite_true]

theorem IsPolynomialCurve.congr {d : ℕ} {f g : ℝ → W} (hf : IsPolynomialCurve d f)
    (h : ∀ t, f t = g t) : IsPolynomialCurve d g := by
  obtain ⟨c, hc⟩ := hf
  exact ⟨c, fun t => by rw [← h t, hc t]⟩

theorem isPolynomialCurve_zero (d : ℕ) : IsPolynomialCurve d (fun _ : ℝ => (0 : W)) :=
  ⟨0, fun t => by simp⟩

theorem IsPolynomialCurve.add {d : ℕ} {f g : ℝ → W} (hf : IsPolynomialCurve d f)
    (hg : IsPolynomialCurve d g) : IsPolynomialCurve d (fun t => f t + g t) := by
  obtain ⟨c, hc⟩ := hf
  obtain ⟨c', hc'⟩ := hg
  exact ⟨c + c', fun t => by simp [hc, hc', smul_add, Finset.sum_add_distrib]⟩

theorem IsPolynomialCurve.smul {d : ℕ} {f : ℝ → W} (hf : IsPolynomialCurve d f) (a : ℝ) :
    IsPolynomialCurve d (fun t => a • f t) := by
  obtain ⟨c, hc⟩ := hf
  exact ⟨a • c, fun t => by simp [hc, Finset.smul_sum, smul_comm a]⟩

theorem isPolynomialCurve_sum {ι : Type*} (s : Finset ι) {d : ℕ} {f : ι → ℝ → W}
    (hf : ∀ i ∈ s, IsPolynomialCurve d (f i)) :
    IsPolynomialCurve d (fun t => ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPolynomialCurve_zero (W := W) d
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem IsPolynomialCurve.mono {d e : ℕ} (hde : d ≤ e) {f : ℝ → W}
    (hf : IsPolynomialCurve d f) : IsPolynomialCurve e f := by
  obtain ⟨c, hc⟩ := hf
  have h := isPolynomialCurve_sum (range (d + 1)) (d := e) (f := fun k t => t ^ k • c k)
    fun k hk => isPolynomialCurve_monomial (by have := Finset.mem_range.1 hk; omega) (c k)
  simpa only [← hc] using h

theorem isPolynomialCurve_const (d : ℕ) (v : W) : IsPolynomialCurve d (fun _ : ℝ => v) := by
  simpa using isPolynomialCurve_monomial (d := d) (Nat.zero_le d) v

theorem IsPolynomialCurve.sub {d : ℕ} {f g : ℝ → W} (hf : IsPolynomialCurve d f)
    (hg : IsPolynomialCurve d g) : IsPolynomialCurve d (fun t => f t - g t) := by
  simpa [sub_eq_add_neg] using hf.add (hg.smul (-1))

theorem IsPolynomialCurve.map {d : ℕ} {f : ℝ → W} (hf : IsPolynomialCurve d f)
    (L : W →ₗ[ℝ] W') : IsPolynomialCurve d (fun t => L (f t)) := by
  obtain ⟨c, hc⟩ := hf
  exact ⟨fun k => L (c k), fun t => by simp [hc, map_sum]⟩

theorem IsPolynomialCurve.bilinear {d e : ℕ} {f : ℝ → W} {g : ℝ → W'}
    (hf : IsPolynomialCurve d f) (hg : IsPolynomialCurve e g) (B : W →ₗ[ℝ] W' →ₗ[ℝ] W'') :
    IsPolynomialCurve (d + e) (fun t => B (f t) (g t)) := by
  obtain ⟨c, hc⟩ := hf
  obtain ⟨c', hc'⟩ := hg
  have h : ∀ t : ℝ, B (f t) (g t) = ∑ b ∈ range (e + 1), ∑ a ∈ range (d + 1),
      t ^ (a + b) • B (c a) (c' b) := fun t => by
    simp only [hc, hc', map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
      Finset.smul_sum, smul_smul]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by
      rw [← pow_add, add_comm]
  simp only [h]
  refine isPolynomialCurve_sum _ fun b hb => isPolynomialCurve_sum _ fun a ha =>
    isPolynomialCurve_monomial ?_ _
  have := Finset.mem_range.1 ha
  have := Finset.mem_range.1 hb
  omega

end Algebraic

section Analytic

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem IsPolynomialCurve.multilinear {W' : Type*} [NormedAddCommGroup W'] [NormedSpace ℝ W']
    {m : ℕ} {d : Fin m → ℕ} {f : Fin m → ℝ → W} (hf : ∀ i, IsPolynomialCurve (d i) (f i))
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin m => W) W') :
    IsPolynomialCurve (∑ i, d i) (fun t => A (fun i => f i t)) := by
  classical
  choose c hc using hf
  have h : ∀ t : ℝ, A (fun i => f i t) = ∑ r ∈ Fintype.piFinset fun i => range (d i + 1),
      t ^ (∑ i, r i) • A (fun i => c i (r i)) := fun t => by
    simp only [hc]
    rw [A.map_sum_finset]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [A.map_smul_univ, Finset.prod_pow_eq_pow_sum]
  simp only [h]
  refine isPolynomialCurve_sum _ fun r hr => isPolynomialCurve_monomial ?_ _
  refine Finset.sum_le_sum fun i _ => ?_
  have := Finset.mem_range.1 (Fintype.mem_piFinset.1 hr i)
  omega

theorem eq_zero_of_norm_sum_le (n p : ℕ) (b : ℕ → W)
    (h : ∀ ε > 0, ∃ δ > 0, ∀ t : ℝ, 0 < t → t < δ →
      ‖∑ k ∈ range (n + 1), t ^ k • b k‖ ≤ ε * t ^ p) :
    ∀ k, k ≤ p → k ≤ n → b k = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hkp hkn
  set B : ℝ := ∑ i ∈ range (n + 1), ‖b i‖ with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun i _ => norm_nonneg _
  have key : ∀ ε > 0, ‖b k‖ ≤ 2 * ε := by
    intro ε hε
    obtain ⟨δ, hδ, hδt⟩ := h ε hε
    set t : ℝ := min (min (δ / 2) (1 / 2)) (ε / (B + 1)) with ht
    have ht0 : 0 < t := by positivity
    have htδ : t < δ := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by linarith)
    have ht1 : t ≤ 1 := ((min_le_left _ _).trans (min_le_right _ _)).trans (by norm_num)
    have htε : t * B ≤ ε := by
      have h1 : t ≤ ε / (B + 1) := min_le_right _ _
      calc t * B ≤ ε / (B + 1) * B := mul_le_mul_of_nonneg_right h1 hB0
        _ ≤ ε := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
          nlinarith
    have hsplit : ‖∑ i ∈ range (n + 1), t ^ i • b i - t ^ k • b k‖ ≤ t ^ (k + 1) * B := by
      have hmem : k ∈ range (n + 1) := Finset.mem_range.2 (by omega)
      have e : ∑ i ∈ range (n + 1), t ^ i • b i - t ^ k • b k =
          ∑ i ∈ range (n + 1), (t ^ i • b i - if i = k then t ^ i • b i else 0) := by
        simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq' (range (n + 1)) k, hmem, ite_true]
      rw [e, hB, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rcases lt_trichotomy i k with hik | hik | hik
      · simp only [ih i hik (by omega) (by omega), hik.ne, ite_false, smul_zero, sub_zero,
          norm_zero]
        positivity
      · subst hik
        simp only [ite_true, sub_self, norm_zero]
        positivity
      · simp only [hik.ne', ite_false, sub_zero]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ht0.le ht1 hik) (norm_nonneg _)
    have hmain := hδt t ht0 htδ
    have htk : ‖t ^ k • b k‖ ≤ ε * t ^ p + t ^ (k + 1) * B := by
      have := norm_sub_le (∑ i ∈ range (n + 1), t ^ i • b i)
        (∑ i ∈ range (n + 1), t ^ i • b i - t ^ k • b k)
      simp only [sub_sub_cancel] at this
      linarith
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)] at htk
    have htpk : t ^ p ≤ t ^ k := pow_le_pow_of_le_one ht0.le ht1 hkp
    have htk0 : 0 < t ^ k := by positivity
    have : t ^ k * ‖b k‖ ≤ t ^ k * (ε + t * B) := by
      calc t ^ k * ‖b k‖ ≤ ε * t ^ p + t ^ (k + 1) * B := htk
        _ ≤ ε * t ^ k + t ^ (k + 1) * B := by nlinarith
        _ = t ^ k * (ε + t * B) := by ring
    have := le_of_mul_le_mul_left this htk0
    linarith
  by_contra hne
  have hpos : 0 < ‖b k‖ := norm_pos_iff.2 hne
  have := key (‖b k‖ / 4) (by positivity)
  linarith

theorem eq_zero_of_norm_sum_le_mul_pow (n : ℕ) (b : ℕ → W) {C t₀ : ℝ} (ht₀ : 0 < t₀)
    (h : ∀ t : ℝ, 0 < t → t ≤ t₀ → ‖∑ k ∈ range (n + 1), t ^ k • b k‖ ≤ C * t ^ (n + 1)) :
    ∀ k, k ≤ n → b k = 0 := by
  intro k hk
  refine eq_zero_of_norm_sum_le n n b (fun ε hε => ?_) k hk hk
  refine ⟨min t₀ (ε / (|C| + 1)), by positivity, fun t ht htδ => ?_⟩
  have h1 : t ≤ t₀ := (lt_of_lt_of_le htδ (min_le_left _ _)).le
  have h2 : t ≤ ε / (|C| + 1) := (lt_of_lt_of_le htδ (min_le_right _ _)).le
  refine (h t ht h1).trans ?_
  have hCt : C * t ≤ ε := by
    calc C * t ≤ |C| * t := mul_le_mul_of_nonneg_right (le_abs_self C) ht.le
      _ ≤ (|C| + 1) * (ε / (|C| + 1)) := by nlinarith [abs_nonneg C]
      _ = ε := by field_simp
  calc C * t ^ (n + 1) = (C * t) * t ^ n := by ring
    _ ≤ ε * t ^ n := mul_le_mul_of_nonneg_right hCt (by positivity)

theorem eq_of_tendsto_atTop (n m : ℕ) (hm : m ≤ n) (c : ℕ → W) (f : ℝ → W) (L : W)
    (hf : ∀ t : ℝ, 0 < t → ∑ k ∈ range (n + 1), t ^ k • c k = t ^ m • f t)
    (hL : Tendsto f atTop (𝓝 L)) : c m = L ∧ ∀ k, m < k → k ≤ n → c k = 0 := by
  set b : ℕ → W := fun i => c (n - i) - if i = n - m then L else 0 with hb
  have hsum : ∀ u : ℝ, 0 < u →
      ∑ i ∈ range (n + 1), u ^ i • b i = u ^ (n - m) • (f u⁻¹ - L) := by
    intro u hu
    have h1 : ∑ i ∈ range (n + 1), u ^ i • c (n - i) =
        ∑ k ∈ range (n + 1), u ^ (n - k) • c k := by
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun k hk => ?_
      have := Finset.mem_range.1 hk
      rw [show n + 1 - 1 - k = n - k by omega, show n - (n - k) = k by omega]
    have h2 : ∑ k ∈ range (n + 1), u ^ (n - k) • c k =
        u ^ n • ∑ k ∈ range (n + 1), u⁻¹ ^ k • c k := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have := Finset.mem_range.1 hk
      rw [smul_smul, pow_sub₀ u hu.ne' (by omega), inv_pow]
    have h3 : u ^ n • (u⁻¹ ^ m • f u⁻¹) = u ^ (n - m) • f u⁻¹ := by
      rw [smul_smul, pow_sub₀ u hu.ne' hm, inv_pow]
    have hmem : n - m ∈ range (n + 1) := Finset.mem_range.2 (by omega)
    simp only [hb, smul_sub, Finset.sum_sub_distrib, smul_ite, smul_zero,
      Finset.sum_ite_eq' (range (n + 1)) (n - m), hmem, ite_true]
    rw [h1, h2, hf u⁻¹ (inv_pos.2 hu), h3]
  have hzero := eq_zero_of_norm_sum_le n (n - m) b (fun ε hε => by
    rw [Metric.tendsto_nhds] at hL
    obtain ⟨T, hT⟩ := Filter.eventually_atTop.1 (hL ε hε)
    refine ⟨1 / (|T| + 1), by positivity, fun u hu hut => ?_⟩
    rw [hsum u hu, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hTu : T ≤ u⁻¹ := by
      have : |T| + 1 < u⁻¹ := by
        rw [lt_inv_comm₀ (by positivity) hu]
        simpa using hut
      linarith [le_abs_self T]
    exact (dist_eq_norm (f u⁻¹) L ▸ (hT u⁻¹ hTu)).le)
  refine ⟨?_, fun k hk1 hk2 => ?_⟩
  · have := hzero (n - m) le_rfl (by omega)
    simpa [hb, show n - (n - m) = m by omega, sub_eq_zero] using this
  · have := hzero (n - k) (by omega) (by omega)
    simpa [hb, show n - (n - k) = k by omega, show n - k ≠ n - m by omega] using this

end Analytic

end B0206.Polynomial
