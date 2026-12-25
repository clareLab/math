module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique
public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

namespace B0127

open Filter Topology Complex
open scoped CStarAlgebra

variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]

theorem exists_selfAdjoint_preimage_norm_le [Nontrivial B] (φ : A →⋆ₐ[ℂ] B) {h : A}
    (hh : IsSelfAdjoint h) : ∃ h' : A, φ h' = φ h ∧ ‖h'‖ ≤ ‖φ h‖ := by
  set r := ‖φ h‖ with hr
  let κ : ℝ → ℝ := fun t => max (-r) (min r t)
  have hκ : Continuous κ := continuous_const.max (continuous_const.min continuous_id)
  have hφh : IsSelfAdjoint (φ h) := hh.map φ
  refine ⟨cfc κ h, ?_, ?_⟩
  · rw [StarAlgHom.map_cfc φ κ h hκ.continuousOn (map_continuous φ) hh hφh]
    conv_rhs => rw [← cfc_id' ℝ (φ h) hφh]
    refine cfc_congr fun t ht => ?_
    have h1 : ‖t‖ ≤ r := spectrum.norm_le_norm_of_mem ht
    rw [Real.norm_eq_abs, abs_le] at h1
    simp only [κ]
    rw [min_eq_right h1.2, max_eq_right h1.1]
  · refine norm_cfc_le (norm_nonneg _) fun t _ => ?_
    have hr0 : 0 ≤ r := norm_nonneg _
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (neg_le_self hr0) (min_le_left _ _)⟩

theorem exists_preimage_norm_le [Nontrivial B] (φ : A →⋆ₐ[ℂ] B) (x : A) :
    ∃ x' : A, φ x' = φ x ∧ ‖x'‖ ≤ 2 * ‖φ x‖ := by
  let h : A := (2⁻¹ : ℂ) • (x + star x)
  let k : A := (2⁻¹ : ℂ) • (I • (star x - x))
  have hx : h + I • k = x := by
    simp only [h, k, smul_smul]
    rw [show I * (2⁻¹ * I) = -(2⁻¹ : ℂ) by rw [mul_left_comm, I_mul_I, mul_neg_one],
      neg_smul, smul_sub, smul_add, ← sub_eq_add_neg]
    rw [show (2⁻¹ : ℂ) • x + (2⁻¹ : ℂ) • star x - ((2⁻¹ : ℂ) • star x - (2⁻¹ : ℂ) • x) =
      ((2⁻¹ : ℂ) + 2⁻¹) • x by rw [add_smul]; abel]
    norm_num
  have hh : IsSelfAdjoint h := by
    show star h = h
    simp only [h, star_smul, star_add, star_star, star_inv₀, star_ofNat]
    rw [add_comm]
  have hk : IsSelfAdjoint k := by
    show star k = k
    simp only [k, star_smul, star_sub, star_star, star_inv₀, star_ofNat, Complex.star_def,
      conj_I]
    rw [neg_smul, ← smul_neg, neg_sub]
  have hφh : ‖φ h‖ ≤ ‖φ x‖ := by
    simp only [h, map_smul, map_add, map_star]
    rw [norm_smul]
    calc ‖(2⁻¹ : ℂ)‖ * ‖φ x + star (φ x)‖ ≤ 2⁻¹ * (‖φ x‖ + ‖φ x‖) := by
          rw [norm_inv, RCLike.norm_ofNat]
          gcongr
          exact (norm_add_le _ _).trans (by rw [norm_star])
      _ = ‖φ x‖ := by ring
  have hφk : ‖φ k‖ ≤ ‖φ x‖ := by
    simp only [k, map_smul, map_sub, map_star]
    rw [norm_smul, norm_smul, norm_I, one_mul]
    calc ‖(2⁻¹ : ℂ)‖ * ‖star (φ x) - φ x‖ ≤ 2⁻¹ * (‖φ x‖ + ‖φ x‖) := by
          rw [norm_inv, RCLike.norm_ofNat]
          gcongr
          exact (norm_sub_le _ _).trans (by rw [norm_star])
      _ = ‖φ x‖ := by ring
  obtain ⟨h', hh1, hh2⟩ := exists_selfAdjoint_preimage_norm_le φ hh
  obtain ⟨k', hk1, hk2⟩ := exists_selfAdjoint_preimage_norm_le φ hk
  refine ⟨h' + I • k', ?_, ?_⟩
  · rw [map_add, map_smul, hh1, hk1, ← map_smul, ← map_add, hx]
  · calc ‖h' + I • k'‖ ≤ ‖h'‖ + ‖k'‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_I, one_mul]
      _ ≤ ‖φ x‖ + ‖φ x‖ := add_le_add (hh2.trans hφh) (hk2.trans hφk)
      _ = 2 * ‖φ x‖ := by ring

theorem isClosed_range_starAlgHom (φ : A →⋆ₐ[ℂ] B) : IsClosed (Set.range φ) := by
  rcases subsingleton_or_nontrivial B with hB | hB
  · exact Set.Subsingleton.isClosed fun a _ b _ => Subsingleton.elim a b
  refine isClosed_of_closure_subset fun T hT => ?_
  have hx : ∀ n : ℕ, ∃ a : A, ‖φ a - T‖ < (1 / 2 : ℝ) ^ n := fun n => by
    obtain ⟨b, ⟨a, rfl⟩, hb⟩ := Metric.mem_closure_iff.mp hT _ (pow_pos one_half_pos n)
    exact ⟨a, by rwa [dist_eq_norm, norm_sub_rev] at hb⟩
  choose x hx using hx
  have hδ : ∀ n, ∃ y : A, φ y = φ (x (n + 1) - x n) ∧ ‖y‖ ≤ 4 * (1 / 2 : ℝ) ^ n := fun n => by
    obtain ⟨y, hy1, hy2⟩ := exists_preimage_norm_le φ (x (n + 1) - x n)
    refine ⟨y, hy1, hy2.trans ?_⟩
    have h1 : ‖φ (x (n + 1) - x n)‖ ≤ (1 / 2 : ℝ) ^ (n + 1) + (1 / 2 : ℝ) ^ n := by
      rw [map_sub, show φ (x (n + 1)) - φ (x n) = (φ (x (n + 1)) - T) - (φ (x n) - T) by abel]
      exact (norm_sub_le _ _).trans (add_le_add (hx _).le (hx _).le)
    have h2 : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ n :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)
    nlinarith
  choose y hy1 hy2 using hδ
  have hsum : Summable y :=
    Summable.of_norm_bounded ((summable_geometric_of_lt_one (by norm_num)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_left 4) hy2
  have hs := hsum.hasSum
  have hφs := hs.map φ (map_continuous φ)
  have hpart : ∀ N, ∑ n ∈ Finset.range N, φ (y n) = φ (x N) - φ (x 0) := fun N => by
    simp only [hy1, map_sub]
    exact Finset.sum_range_sub (fun n => φ (x n)) N
  have hlim : Tendsto (fun N => φ (x N) - φ (x 0)) atTop (𝓝 (T - φ (x 0))) := by
    refine Tendsto.sub_const ?_ _
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun N => (hx N).le) ?_
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h1 := hφs.tendsto_sum_nat
  simp only [Function.comp_apply, hpart] at h1
  have h2 := tendsto_nhds_unique h1 hlim
  exact ⟨x 0 + ∑' n, y n, by rw [map_add, h2, add_sub_cancel]⟩

end B0127
