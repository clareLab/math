module

public import SelbergOrthogonality.DensityUpper.ZeroDisc
public import SelbergOrthogonality.DensityUpper.DiscArea

@[expose] public section

noncomputable section
open Real Filter Set Metric MeasureTheory
open scoped ENNReal
namespace Selberg

theorem orders_le_disc {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g univ) (c : ℂ) (S : Finset ℂ)
    (hS : ∀ ρ ∈ S, ρ ∈ closedBall c 2) :
    ((∑ ρ ∈ S, analyticOrderNatAt g ρ : ℕ) : ℝ) ≤
      ((∑ᶠ w, MeromorphicOn.divisor g (closedBall c 2) w : ℤ) : ℝ) := by
  classical
  set D := MeromorphicOn.divisor g (closedBall c 2) with hD
  have hgc : AnalyticOnNhd ℂ g (closedBall c 2) := hg.mono (subset_univ _)
  have hfin : (Function.support D).Finite := D.finiteSupport (isCompact_closedBall c 2)
  have hD0 : ∀ w, 0 ≤ D w := fun w => MeromorphicOn.AnalyticOnNhd.divisor_nonneg hgc w
  have h1 : ∑ᶠ w, D w = ∑ w ∈ S ∪ hfin.toFinset, D w := by
    apply finsum_eq_sum_of_support_subset
    intro w hw
    simp only [Finset.coe_union, Set.Finite.coe_toFinset, mem_union]
    exact Or.inr hw
  have h2 : ∑ ρ ∈ S, (analyticOrderNatAt g ρ : ℤ) = ∑ ρ ∈ S, D ρ :=
    Finset.sum_congr rfl fun ρ hρ => (divisor_eq_orderNat hgc (hS ρ hρ)).symm
  have h3 : ∑ ρ ∈ S, D ρ ≤ ∑ w ∈ S ∪ hfin.toFinset, D w :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun w _ _ => hD0 w)
  have h4 : ((∑ ρ ∈ S, analyticOrderNatAt g ρ : ℕ) : ℤ) ≤ ∑ᶠ w, D w := by
    push_cast
    rw [h2, h1]
    exact h3
  exact_mod_cast h4

theorem norm_sub_center (z : ℂ) : ‖z - ((2 : ℂ) + (z.im : ℂ) * Complex.I)‖ = |z.re - 2| := by
  have e : z - ((2 : ℂ) + (z.im : ℂ) * Complex.I) = ((z.re - 2 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp
  rw [e, Complex.norm_real, Real.norm_eq_abs]

theorem count_area {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g univ) {K₀ : ℝ} (hK₀ : 0 ≤ K₀)
    (hdisc : ∀ t : ℝ, ((∑ᶠ w, MeromorphicOn.divisor g (closedBall ((2 : ℂ) + t * Complex.I) 2) w : ℤ) : ℝ) ≤
      K₀ * Real.log (4 + |t|))
    (S : Finset ℂ) {r u M c₀ : ℝ} (hru : r ≤ u)
    (E : Set ℂ) (hE : ∀ z ∈ E, u ≤ z.re ∧ z.re ≤ 2 ∧ |z.im| ≤ M)
    (hS : ∀ ρ ∈ S, ENNReal.ofReal c₀ ≤ volume (ball ρ r ∩ E)) :
    ((∑ ρ ∈ S, analyticOrderNatAt g ρ : ℕ) : ℝ≥0∞) * ENNReal.ofReal c₀ ≤
      ENNReal.ofReal (K₀ * Real.log (4 + M)) * volume E := by
  classical
  have hpt : ∀ z ∈ E, ∑ ρ ∈ S, (analyticOrderNatAt g ρ : ℝ≥0∞) * (ball ρ r).indicator 1 z ≤
      ENNReal.ofReal (K₀ * Real.log (4 + M)) := by
    intro z hz
    obtain ⟨hz1, hz2, hz3⟩ := hE z hz
    have e : ∑ ρ ∈ S, (analyticOrderNatAt g ρ : ℝ≥0∞) * (ball ρ r).indicator 1 z =
        ∑ ρ ∈ S.filter (fun ρ => z ∈ ball ρ r), (analyticOrderNatAt g ρ : ℝ≥0∞) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      by_cases hzρ : z ∈ ball ρ r
      · rw [Set.indicator_of_mem hzρ, ite_eq_left hzρ, Pi.one_apply, mul_one]
      · rw [Set.indicator_of_notMem hzρ, ite_eq_right hzρ, mul_zero]
    rw [e]
    have hsub : ∀ ρ ∈ S.filter (fun ρ => z ∈ ball ρ r),
        ρ ∈ closedBall ((2 : ℂ) + (z.im : ℂ) * Complex.I) 2 := by
      intro ρ hρ
      rw [Finset.mem_filter, mem_ball] at hρ
      rw [mem_closedBall]
      calc dist ρ ((2 : ℂ) + (z.im : ℂ) * Complex.I)
          ≤ dist ρ z + dist z ((2 : ℂ) + (z.im : ℂ) * Complex.I) := dist_triangle _ _ _
        _ ≤ r + (2 - u) := by
            gcongr
            · rw [dist_comm]; exact hρ.2.le
            · rw [dist_eq_norm, norm_sub_center, abs_of_nonpos (by linarith)]
              linarith
        _ ≤ 2 := by linarith
    have hb := orders_le_disc hg _ _ hsub
    have hd := hdisc z.im
    have hlog : K₀ * Real.log (4 + |z.im|) ≤ K₀ * Real.log (4 + M) := by
      gcongr
    have hcast : (∑ ρ ∈ S.filter (fun ρ => z ∈ ball ρ r), (analyticOrderNatAt g ρ : ℝ≥0∞)) =
        ENNReal.ofReal ((∑ ρ ∈ S.filter (fun ρ => z ∈ ball ρ r), analyticOrderNatAt g ρ : ℕ) : ℝ) := by
      rw [ENNReal.ofReal_natCast, Nat.cast_sum]
    rw [hcast]
    exact ENNReal.ofReal_le_ofReal (hb.trans (hd.trans hlog))
  calc ((∑ ρ ∈ S, analyticOrderNatAt g ρ : ℕ) : ℝ≥0∞) * ENNReal.ofReal c₀
      = ∑ ρ ∈ S, (analyticOrderNatAt g ρ : ℝ≥0∞) * ENNReal.ofReal c₀ := by
        push_cast; rw [Finset.sum_mul]
    _ ≤ ∑ ρ ∈ S, (analyticOrderNatAt g ρ : ℝ≥0∞) * volume (ball ρ r ∩ E) :=
        Finset.sum_le_sum fun ρ hρ => by gcongr; exact hS ρ hρ
    _ = ∑ ρ ∈ S, ∫⁻ z in E, (analyticOrderNatAt g ρ : ℝ≥0∞) * (ball ρ r).indicator 1 z := by
        refine Finset.sum_congr rfl fun ρ _ => ?_
        rw [lintegral_const_mul _ ((measurable_one).indicator measurableSet_ball),
          lintegral_indicator_one measurableSet_ball, Measure.restrict_apply measurableSet_ball]
    _ = ∫⁻ z in E, ∑ ρ ∈ S, (analyticOrderNatAt g ρ : ℝ≥0∞) * (ball ρ r).indicator 1 z :=
        (lintegral_finsetSum _ fun ρ _ =>
          ((measurable_one).indicator measurableSet_ball).const_mul _).symm
    _ ≤ ∫⁻ _ in E, ENNReal.ofReal (K₀ * Real.log (4 + M)) := setLIntegral_mono measurable_const hpt
    _ = ENNReal.ofReal (K₀ * Real.log (4 + M)) * volume E := setLIntegral_const _ _

end Selberg
