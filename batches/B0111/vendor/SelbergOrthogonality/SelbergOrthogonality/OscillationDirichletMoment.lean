module

public import SelbergOrthogonality.OscillationMeanSquare
public import SelbergOrthogonality.GeneralDegreeEstimates
public import SelbergOrthogonality.GeneralDegreeBlockRecovery
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import PrimeNumberTheoremAnd.Mathlib.NumberTheory.Sieve.AuxResults

@[expose] public section

noncomputable section

open Filter Finset Real Set MeasureTheory
open scoped Topology

namespace Selberg

theorem normalizedSecondMoment_sum_le {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ}
    {T : ℝ} (hT : 0 < T) (hf : ∀ j ∈ s, Continuous (f j)) :
    normalizedSecondMoment (∑ j ∈ s, f j) T ≤
      ∑ j ∈ s, normalizedSecondMoment (f j) T := by
  let μ := (volume : Measure ℝ).restrict (Ioc (-T) T)
  have ht : -T ≤ T := by linarith
  have hμ : IsFiniteMeasure μ := ⟨by
    rw [show μ = volume.restrict (Ioc (-T) T) from rfl, Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  have hLp (j : ι) (hj : j ∈ s) : MemLp (f j) 2 μ := by
    obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc (-T) T) (hf j hj).continuousOn
    exact MemLp.of_bound (hf j hj).aestronglyMeasurable C
      ((ae_restrict_mem measurableSet_Ioc).mono fun x hx => hC x (Ioc_subset_Icc_self hx))
  have he (g : ℝ → ℂ) (hg : Continuous g) :
      normalizedSecondMoment g T = √(T⁻¹) * lpNorm g 2 μ := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hg.aestronglyMeasurable]
    simp only [normalizedSecondMoment, intervalIntegral.integral_of_le ht, ENNReal.toReal_ofNat,
      Real.rpow_two]
    rw [Real.sqrt_mul (inv_nonneg.mpr hT.le), Real.sqrt_eq_rpow (x := ∫ x in Ioc (-T) T, ‖g x‖ ^ 2)]
    rw [one_div]
  have hsf : Continuous (∑ j ∈ s, f j) := by
    have he' : (∑ j ∈ s, f j) = fun x => ∑ j ∈ s, f j x := by
      funext x
      exact Finset.sum_apply x s f
    rw [he']
    exact continuous_finsetSum _ hf
  rw [he _ hsf, sum_congr rfl (fun j hj => he _ (hf j hj))]
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (lpNorm_sum_le hLp (by norm_num)) (Real.sqrt_nonneg _)

theorem normalizedSecondMoment_tsum_bound {g : ℕ → ℝ → ℂ} (hg : ∀ j, Continuous (g j))
    {T L : ℝ} (hT : 0 < T) {C : ℕ → ℝ} (hC : Summable C)
    (hbound : ∀ j t, ‖g j t‖ ≤ C j)
    (hL : ∀ N : ℕ, ∑ j ∈ range N, normalizedSecondMoment (g j) T ≤ L) :
    normalizedSecondMoment (fun t => ∑' j : ℕ, g j t) T ≤ L := by
  let μ := (volume : Measure ℝ).restrict (Ioc (-T) T)
  let H := ∑' j : ℕ, C j
  have hT' : -T ≤ T := by linarith
  have hμ : IsFiniteMeasure μ := ⟨by
    rw [show μ = volume.restrict (Ioc (-T) T) from rfl, Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  let G (N : ℕ) (t : ℝ) := ∑ j ∈ range N, g j t
  let F (t : ℝ) := ∑' j : ℕ, g j t
  have hCn (j : ℕ) : 0 ≤ C j := (norm_nonneg _).trans (hbound j 0)
  have hG (N : ℕ) (t : ℝ) : ‖G N t‖ ≤ H :=
    ((norm_sum_le _ _).trans (sum_le_sum (fun j _ => hbound j t))).trans
      (hC.sum_le_tsum _ (fun j _ => hCn j))
  have hpoint (t : ℝ) : Tendsto (fun N => ‖G N t‖^2) atTop (𝓝 (‖F t‖^2)) := by
    have ht := ((hC.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => hbound j t)).of_norm.hasSum).tendsto_sum_nat
    exact (ht.norm).pow 2
  have hi : Tendsto (fun N => ∫ t, ‖G N t‖^2 ∂μ) atTop (𝓝 (∫ t, ‖F t‖^2 ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => H^2) ?_ ?_
      (integrable_const (H^2)) ?_
    · exact Eventually.of_forall fun N =>
        ((continuous_finsetSum _ (fun j _ => hg j)).norm.pow _).aestronglyMeasurable
    · exact Eventually.of_forall fun N => ae_of_all _ fun t => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hG N t) 2
    · exact ae_of_all _ hpoint
  have hlim := (hi.const_mul T⁻¹).sqrt
  unfold normalizedSecondMoment
  rw [intervalIntegral.integral_of_le hT']
  apply le_of_tendsto hlim
  exact Eventually.of_forall fun N => by
    have hN := (normalizedSecondMoment_sum_le (range N) hT (fun j _ => hg j)).trans (hL N)
    unfold normalizedSecondMoment at hN
    rw [intervalIntegral.integral_of_le hT'] at hN
    simpa only [G, Finset.sum_apply] using hN

theorem normalizedSecondMoment_le_mul {T K : ℝ} (hT : 0 < T) (hK : 0 ≤ K)
    {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ t ∈ Icc (-T) T, ‖f t‖ ≤ K*‖g t‖) :
    normalizedSecondMoment f T ≤ K*normalizedSecondMoment g T := by
  have ht : -T ≤ T := by linarith
  have hI : (∫ t in -T..T, ‖f t‖^2) ≤ ∫ t in -T..T, K^2*‖g t‖^2 :=
    intervalIntegral.integral_mono_on ht ((hf.norm.pow _).intervalIntegrable _ _)
      ((continuous_const.mul (hg.norm.pow _)).intervalIntegrable _ _)
      (fun t hmem => (pow_le_pow_left₀ (norm_nonneg _) (h t hmem) 2).trans_eq (mul_pow _ _ _))
  unfold normalizedSecondMoment
  rw [intervalIntegral.integral_const_mul] at hI
  refine (sqrt_le_sqrt (mul_le_mul_of_nonneg_left hI (inv_nonneg.mpr hT.le))).trans_eq ?_
  rw [mul_left_comm, sqrt_mul (sq_nonneg _), sqrt_sq hK]

theorem normalizedSecondMoment_neg_time (f : ℝ → ℂ) (T : ℝ) :
    normalizedSecondMoment (fun t => f (-t)) T = normalizedSecondMoment f T := by
  unfold normalizedSecondMoment
  rw [intervalIntegral.integral_comp_neg (f := fun t => ‖f t‖^2), neg_neg]

theorem dyadic_soft_cutoff_bound {Q r : ℝ} (hQ : 1 ≤ Q) (hr : 0 < r) (hr' : r < 1) :
    Summable (fun j : ℕ => ((2:ℝ)^j)^r * min 1 (Q/(2:ℝ)^j)) ∧
    (∑' j : ℕ, ((2:ℝ)^j)^r * min 1 (Q/(2:ℝ)^j)) ≤
      (((2:ℝ)^r / ((2:ℝ)^r-1)) + (1-(2:ℝ)^(r-1))⁻¹)*Q^r := by
  let N := Nat.log 2 ⌊Q⌋₊
  let a (j : ℕ) := ((2:ℝ)^j)^r * min 1 (Q/(2:ℝ)^j)
  have hQ₀ := zero_lt_one.trans_le hQ
  have hN : (2:ℝ)^N ≤ Q := (by
    exact_mod_cast (Nat.pow_log_le_self 2 (Nat.floor_pos.mpr hQ).ne') :
      (2:ℝ)^N ≤ (⌊Q⌋₊:ℝ)).trans (Nat.floor_le hQ₀.le)
  have hN' : Q ≤ (2:ℝ)^(N+1) := (Nat.lt_floor_add_one Q).le.trans
    (by exact_mod_cast Nat.lt_pow_succ_log_self (by decide : (1:ℕ)<2) ⌊Q⌋₊)
  obtain ⟨hs,hb⟩ := dyadic_sum_from (b := r-1) (by linarith) hQ₀ (N+1) hN'
  have hdom (j : ℕ) : a (j+(N+1)) ≤ Q*(((2:ℝ)^(N+1+j))^(r-1)) := by
    rw [show j+(N+1)=N+1+j by omega]
    unfold a
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (rpow_nonneg (by positivity) _)).trans_eq ?_
    rw [rpow_sub (by positivity), rpow_one]
    ring
  have htail : Summable (fun j : ℕ => a (j+(N+1))) :=
    (hs.mul_left Q).of_nonneg_of_le (fun _ => by dsimp [a]; positivity) hdom
  have hall : Summable a := (summable_nat_add_iff (N+1)).mp htail
  refine ⟨hall, ?_⟩
  rw [← hall.sum_add_tsum_nat_add (N+1)]
  have ht : (∑' j : ℕ, a (j+(N+1))) ≤ (1-(2:ℝ)^(r-1))⁻¹*Q^r := by
    refine (htail.tsum_le_tsum hdom (hs.mul_left Q)).trans ?_
    rw [tsum_mul_left]
    apply (mul_le_mul_of_nonneg_left hb hQ₀.le).trans_eq
    rw [rpow_sub hQ₀, rpow_one]
    field_simp [hQ₀.ne']
  have hhead : (∑ j ∈ range (N+1), a j) ≤ ((2:ℝ)^r / ((2:ℝ)^r-1))*Q^r := by
    refine (sum_le_sum (g := fun j => ((2:ℝ)^j)^r) (fun j _ => ?_)).trans
      (dyadic_sum_through hr N hN)
    exact mul_le_of_le_one_right (rpow_nonneg (by positivity) _) (min_le_left _ _)
  exact (add_le_add hhead ht).trans_eq (by ring)

theorem log_le_rpow_on_Ici_one {x ε : ℝ} (hx : 1 ≤ x) (hε : 0 < ε) :
    log x ≤ x^ε / ε := by
  have hx₀ := zero_lt_one.trans_le hx
  have he := log_le_sub_one_of_pos (rpow_pos_of_pos hx₀ ε)
  rw [log_rpow hx₀] at he
  rw [le_div_iff₀ hε]
  linarith

theorem taperedDirichlet_summable {p Q D : ℝ} (hp : 0 < p) (hQ : 0 < Q) (hD : 0 ≤ D)
    {c : ℕ → ℂ} (hc₀ : c 0 = 0)
    (hc : ∀ n : ℕ, ‖c n‖ ≤ D*(n:ℝ)^(-p)*min 1 (Q/n)) : Summable (fun n : ℕ => ‖c n‖) := by
  have hZ := (summable_nat_rpow_inv.mpr (show 1 < 1+p by linarith)).mul_left (D*Q)
  refine hZ.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
  by_cases hn : n = 0
  · subst n
    rw [hc₀, norm_zero]
    exact mul_nonneg (mul_nonneg hD hQ.le) (inv_nonneg.mpr (rpow_nonneg (Nat.cast_nonneg _) _))
  have hn' : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  refine ((hc n).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))).trans_eq ?_
  rw [← rpow_neg hn'.le, show -(1+p) = -p-1 by ring, rpow_sub hn', rpow_one]
  ring

end Selberg
