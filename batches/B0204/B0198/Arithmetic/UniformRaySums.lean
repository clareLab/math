module

public import B0198.Arithmetic.SharpRaySum
public import B0198.Arithmetic.SmoothSignedEstimate
public import B0198.Arithmetic.QuadraticRectangle

public section

namespace B0198.Arithmetic

open NumberField Module
open scoped ContDiff

universe u

theorem smoothRaySum_degree (p n : ℕ) (W : ℝ → ℂ) (hw : ContDiff ℝ ∞ W)
    (hc : HasCompactSupport W) (hs : tsupport W ⊆ Set.Ioi 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : Type u) [Field K] [NumberField K], finrank ℚ K = n →
    ∀ χ : RayCharacter K, χ.Nonprincipal → ∀ Y : ℝ, 1 ≤ Y →
      ‖∑ᶠ I : IntegralIdeal K, W (idealNorm I / Y) * χ.value I.val‖ ≤
        C * discriminantModulus χ.modulus ^ (p + 2) * Y ^ (1 - ((p + 1 : ℕ) : ℝ) / n) := by
  obtain ⟨A, ha, he⟩ := hc.isCompact.isBounded.subset_ball_lt 1 0
  have hA (x : ℝ) (hx : A < x) : W x = 0 := by
    by_contra hn
    have hh := he (subset_closure (show x ∈ Function.support W from hn))
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    exact hx.not_ge ((le_abs_self x).trans hh.le)
  have h0 : 0 ∉ tsupport W := fun h => lt_irrefl _ (hs h)
  obtain ⟨D, hd⟩ := hw.continuous.bounded_above_of_compact_support hc
  have hp := (norm_nonneg _).trans (hd 0)
  apply weightedSum_degree (p + 1) n ha.le (image_eq_zero_of_notMem_tsupport h0) hA
    (add_pos_of_nonneg_of_pos hp one_pos)
    (fun x => (hd x).trans (le_add_of_nonneg_right one_pos.le))
  exact fun K _ _ _ => smoothSignedEstimate K hw h0 ha.le hA p

theorem rapidDecayRaySum : Statements.RapidDecayRaySum := by
  intro d W hw hc hs
  obtain ⟨C, hC, h⟩ := smoothRaySum_degree (2 * d + 1) d W hw hc hs
  refine ⟨C, hC, fun K _ _ hd χ hχ Y hy => ?_⟩
  have hp : 0 < d := hd ▸ Module.finrank_pos (R := ℚ) (M := K)
  have hn : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have he : 1 - ((2 * d + 1 + 1 : ℕ) : ℝ) / d = -1 - 2 / (d : ℝ) := by
    push_cast
    field_simp
    ring
  refine (h K hd χ hχ Y hy).trans ?_
  rw [he]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC.le) (by positivity)
  exact pow_le_pow_right₀ (discriminantModulus_one χ.modulus)
    (show 2 * d + 1 + 2 ≤ 4 * d + 2 by omega)

theorem smoothRaySum : Statements.SmoothRaySum :=
  smoothRaySum_of_rapidDecay rapidDecayRaySum

theorem quadraticRectangle : Statements.QuadraticRectangle :=
  quadraticRectangle_of_smooth smoothRaySum

end B0198.Arithmetic
