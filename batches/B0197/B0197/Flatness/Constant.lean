module

public import B0197.Flatness.Flat

@[expose] public section

namespace B0197

open Statements MeasureTheory Filter Topology Metric

noncomputable section

variable {k : ℕ}

theorem norm_sub_le_sum_abs_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι] (B : OrthonormalBasis ι ℝ E) (v w : E) :
    ‖v - w‖ ≤ ∑ s, |inner ℝ v (B s) - inner ℝ w (B s)| := by
  calc ‖v - w‖ = ‖∑ s, inner ℝ (B s) (v - w) • B s‖ := by rw [B.sum_repr']
    _ ≤ ∑ s, ‖inner ℝ (B s) (v - w) • B s‖ := norm_sum_le _ _
    _ = ∑ s, |inner ℝ v (B s) - inner ℝ w (B s)| := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [norm_smul, B.orthonormal.1 s, mul_one, Real.norm_eq_abs, real_inner_comm,
          inner_sub_left]

variable [Fact (0 < k)]

theorem exists_subseq_tendsto_flat (hk : 0 < k) {b : ℕ → Test k}
    (hb : ∀ n, b n ∈ testBall k) {c : ℕ → Heis k × ℤ}
    (hnc : ∀ (s r : ℕ) (ψ : ℕ → ℕ), StrictMono ψ →
      ¬ IsComparable (c ∘ ψ) (listedSystem b s r ∘ ψ)) :
    ∃ (ψ : ℕ → ℕ) (κ : HorizontalSpace k), StrictMono ψ ∧ ∀ R : ℝ, 0 < R →
      Tendsto (fun n => ∫ y in closedBall (1 : Heis k) R,
        ‖gradientField hk (b (ψ n)) ((coordinateMap (c (ψ n)).1 (c (ψ n)).2).symm y) - κ‖)
        atTop (𝓝 0) := by
  set B := stdOrthonormalBasis ℝ (HorizontalSpace k)
  set d := Module.finrank ℝ (HorizontalSpace k)
  set P : Fin d → (Fin k → ℝ) × (Fin k → ℝ) := fun s => (horizontalEquiv k).symm (B s)
  have hP : ∀ s, horizontalEquiv k (P s) = B s := fun s =>
    (horizontalEquiv k).apply_symm_apply _
  set κs : ℕ → Fin d → ℝ := fun n s => partialComponent (b n) (P s) (-(c n).2 - 1) (c n).1
  choose C hC0 hC using fun s => abs_partialComponent_le hk (P s)
  have hbdd : ∀ n, κs n ∈ closedBall (0 : Fin d → ℝ) (∑ s, C s) := fun n => by
    rw [mem_closedBall, dist_zero_right,
      pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun s _ => hC0 s)]
    intro s
    rw [Real.norm_eq_abs]
    exact (hC s (b n) (hb n) _ _).trans
      (Finset.single_le_sum (f := C) (fun t _ => hC0 t) (Finset.mem_univ s))
  obtain ⟨l, -, ψ, hψ, hlim⟩ := (isCompact_closedBall (0 : Fin d → ℝ) (∑ s, C s)).tendsto_subseq
    hbdd
  set κ : HorizontalSpace k := ∑ s, l s • B s
  have hκ : ∀ s, inner ℝ κ (B s) = l s := fun s => by
    rw [B.orthonormal.inner_left_fintype]
    rfl
  refine ⟨ψ, κ, hψ, fun R hR => ?_⟩
  set V := volume.real (closedBall (1 : Heis k) R)
  have h1 : ∀ s, Tendsto (fun n => ∫ y in closedBall (1 : Heis k) R,
      |inner ℝ (gradientField hk (b (ψ n)) ((coordinateMap (c (ψ n)).1 (c (ψ n)).2).symm y))
        (B s) - κs (ψ n) s|) atTop (𝓝 0) := fun s => by
    have h := (tendsto_setIntegral_flat_component hk hb hnc (P s) hR).comp hψ.tendsto_atTop
    simp only [hP, Function.comp_def] at h
    exact h
  have h2 : ∀ s, Tendsto (fun n => |κs (ψ n) s - l s|) atTop (𝓝 0) := fun s => by
    have h := ((continuous_apply s).tendsto l).comp hlim
    have h' := (tendsto_sub_nhds_zero_iff.2 h).abs
    rw [abs_zero] at h'
    exact h'
  have hup : Tendsto (fun n => (∑ s, ∫ y in closedBall (1 : Heis k) R,
      |inner ℝ (gradientField hk (b (ψ n)) ((coordinateMap (c (ψ n)).1 (c (ψ n)).2).symm y))
        (B s) - κs (ψ n) s|) + V * ∑ s, |κs (ψ n) s - l s|) atTop (𝓝 0) := by
    have h3 := (tendsto_finsetSum Finset.univ fun s _ => h1 s).add
      ((tendsto_finsetSum Finset.univ fun s _ => h2 s).const_mul V)
    simp only [Finset.sum_const_zero, mul_zero, add_zero] at h3
    exact h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
    (fun n => integral_nonneg fun y => norm_nonneg _) fun n => ?_
  set τ := (coordinateMap (c (ψ n)).1 (c (ψ n)).2).symm
  have hBc := isCompact_closedBall (1 : Heis k) R
  have hcF : Continuous fun y => gradientField hk (b (ψ n)) (τ y) :=
    (gradientField hk (b (ψ n))).continuous.comp τ.continuous
  have hcs : ∀ s, Continuous fun y =>
      |inner ℝ (gradientField hk (b (ψ n)) (τ y)) (B s) - κs (ψ n) s| := fun s =>
    ((hcF.inner continuous_const).sub continuous_const).abs
  have hint : ∀ s, IntegrableOn (fun y =>
      |inner ℝ (gradientField hk (b (ψ n)) (τ y)) (B s) - κs (ψ n) s|)
      (closedBall (1 : Heis k) R) volume := fun s =>
    (hcs s).continuousOn.integrableOn_compact hBc
  have hintS : IntegrableOn (fun y => ∑ s,
      |inner ℝ (gradientField hk (b (ψ n)) (τ y)) (B s) - κs (ψ n) s|)
      (closedBall (1 : Heis k) R) volume := integrable_finsetSum _ fun s _ => hint s
  have hint1 : IntegrableOn (fun y => ‖gradientField hk (b (ψ n)) (τ y) - κ‖)
      (closedBall (1 : Heis k) R) volume :=
    ((hcF.sub continuous_const).norm).continuousOn.integrableOn_compact hBc
  have hint2 : IntegrableOn (fun y => (∑ s,
      |inner ℝ (gradientField hk (b (ψ n)) (τ y)) (B s) - κs (ψ n) s|) +
        ∑ s, |κs (ψ n) s - l s|) (closedBall (1 : Heis k) R) volume :=
    hintS.add (integrableOn_const measure_closedBall_lt_top.ne)
  have hpt : ∀ y ∈ closedBall (1 : Heis k) R, ‖gradientField hk (b (ψ n)) (τ y) - κ‖ ≤
      (∑ s, |inner ℝ (gradientField hk (b (ψ n)) (τ y)) (B s) - κs (ψ n) s|) +
        ∑ s, |κs (ψ n) s - l s| := fun y _ => by
    refine (norm_sub_le_sum_abs_inner B _ κ).trans ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [hκ s]
    exact abs_sub_le _ _ _
  refine (setIntegral_mono_on hint1 hint2 measurableSet_closedBall hpt).trans (le_of_eq ?_)
  rw [integral_add hintS (integrableOn_const measure_closedBall_lt_top.ne),
    integral_finsetSum _ fun s _ => hint s, setIntegral_const, smul_eq_mul]

end

end B0197
