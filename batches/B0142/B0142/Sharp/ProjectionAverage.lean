module

public import B0142.Sharp.Minkowski
public import B0142.Sharp.RandomProjection
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Real Set Filter Topology WithLp
open scoped ENNReal RealInnerProductSpace

variable {K N : ℕ}

theorem randomProjection_sub (ε : Fin K × Fin N → Bool) (x y : Fin N → ℝ) (a : Fin K) :
    randomProjection ε (fun j ↦ x j - y j) a = randomProjection ε x a - randomProjection ε y a := by
  unfold randomProjection
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

theorem abs_randomProjection_le (hK : 0 < K) (ε : Fin K × Fin N → Bool) {x : Fin N → ℝ}
    {c : ℝ} (hx : ∀ j, |x j| ≤ c) (a : Fin K) : |randomProjection ε x a| ≤ N * c := by
  have hs : 1 ≤ √(K : ℝ) := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hK)
  unfold randomProjection
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j, |rademacher (ε (a, j)) * x j / √K| ≤ ∑ _j : Fin N, c :=
        Finset.sum_le_sum fun j _ ↦ by
          rw [abs_div, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < √K)]
          have h1 : |rademacher (ε (a, j))| = 1 := by cases ε (a, j) <;> norm_num
          rw [h1, one_mul]
          exact (div_le_self (abs_nonneg _) hs).trans (hx j)
    _ = N * c := by simp

theorem measurable_randomProjection (ε : Fin K × Fin N → Bool) (a : Fin K) :
    Measurable fun x : EuclideanSpace ℝ (Fin N) ↦ randomProjection ε (ofLp x) a := by
  unfold randomProjection
  exact Finset.measurable_sum _ fun j _ ↦ (measurable_const.mul
    (by exact (EuclideanSpace.proj j).continuous.measurable)).div_const _

noncomputable def projectionVector (ε : Fin K × Fin N → Bool) (x : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin K) :=
  toLp 2 fun a ↦ randomProjection ε (ofLp x) a

theorem projectionVector_apply (ε : Fin K × Fin N → Bool) (x : EuclideanSpace ℝ (Fin N))
    (a : Fin K) : projectionVector ε x a = randomProjection ε (ofLp x) a := rfl

theorem measurable_projectionVector (ε : Fin K × Fin N → Bool) :
    Measurable (projectionVector (K := K) ε) :=
  (measurable_toLp 2 _).comp (measurable_pi_iff.2 fun a ↦ measurable_randomProjection ε a)

theorem abs_apply_le_of_norm_le {x : EuclideanSpace ℝ (Fin N)} (hx : ‖x‖ ≤ 1) (j : Fin N) :
    |x j| ≤ 1 := by
  have := PiLp.norm_apply_le x j
  rw [Real.norm_eq_abs] at this
  exact this.trans hx

theorem norm_projectionVector_le (hK : 0 < K) (ε : Fin K × Fin N → Bool)
    {x : EuclideanSpace ℝ (Fin N)} (hx : ‖x‖ ≤ 1) : ‖projectionVector ε x‖ ≤ √K * N := by
  rw [EuclideanSpace.norm_eq]
  calc √(∑ a, ‖projectionVector ε x a‖ ^ 2) ≤ √(∑ _a : Fin K, (N : ℝ) ^ 2) :=
        Real.sqrt_le_sqrt (Finset.sum_le_sum fun a _ ↦ by
          rw [Real.norm_eq_abs, projectionVector_apply]
          exact pow_le_pow_left₀ (abs_nonneg _)
            ((abs_randomProjection_le hK ε (abs_apply_le_of_norm_le hx) a).trans_eq (mul_one _)) 2)
    _ = √K * N := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]

variable {d : ℕ} {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] {P : Measure Ω}
  [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
theorem integral_randomProjection (ε : Fin K × Fin N → Bool) {F : Ω → Fin N → ℝ}
    (hF : ∀ j, Integrable (fun ω ↦ F ω j) P) (a : Fin K) :
    ∫ ω, randomProjection ε (F ω) a ∂P = randomProjection ε (fun j ↦ ∫ ω, F ω j ∂P) a := by
  unfold randomProjection
  rw [integral_finsetSum _ fun j _ ↦ ((hF j).const_mul _).div_const _]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_div, integral_const_mul]

theorem likelihood_sum {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : Measurable X) {ι : Type*}
    (s : Finset ι) {u : ι → Ω → ℝ} (hu : ∀ i, Measurable (u i)) {C : ℝ}
    (huC : ∀ i ω, |u i ω| ≤ C) (y : EuclideanSpace ℝ (Fin d)) :
    likelihood P X (fun ω ↦ ∑ i ∈ s, u i ω) y = ∑ i ∈ s, likelihood P X (u i) y := by
  unfold likelihood
  rw [← integral_finsetSum _ fun i _ ↦
    integrable_mul_likelihoodRatio (hu i).aestronglyMeasurable (huC i) hX y]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  simp only
  rw [Finset.sum_mul]

theorem likelihood_randomProjection {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : Measurable X)
    (ε : Fin K × Fin N → Bool) {u : Fin N → Ω → ℝ} (hu : ∀ j, Measurable (u j)) {C : ℝ}
    (huC : ∀ j ω, |u j ω| ≤ C) (a : Fin K) (y : EuclideanSpace ℝ (Fin d)) :
    likelihood P X (fun ω ↦ randomProjection ε (fun j ↦ u j ω) a) y =
      randomProjection ε (fun j ↦ likelihood P X (u j) y) a := by
  unfold randomProjection
  have e : (fun ω ↦ ∑ j, rademacher (ε (a, j)) * u j ω / √K) =
      fun ω ↦ ∑ j, rademacher (ε (a, j)) / √K * u j ω := by
    funext ω
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hb : ∀ j ω, |rademacher (ε (a, j)) / √K * u j ω| ≤ 1 / √K * C := fun j ω ↦ by
    have h1 : |rademacher (ε (a, j))| = 1 := by cases ε (a, j) <;> norm_num
    rw [abs_mul, abs_div, h1, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left (huC j ω) (by positivity)
  rw [e, likelihood_sum hX Finset.univ (u := fun j ω ↦ rademacher (ε (a, j)) / √K * u j ω)
    (fun j ↦ measurable_const.mul (hu j)) hb]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [likelihood_const_mul]
  ring

theorem measurable_randomProjection_comp (ε : Fin K × Fin N → Bool) {u : Fin N → Ω → ℝ}
    (hu : ∀ j, Measurable (u j)) (a : Fin K) :
    Measurable fun ω ↦ randomProjection ε (fun j ↦ u j ω) a := by
  unfold randomProjection
  exact Finset.measurable_sum _ fun j _ ↦ (measurable_const.mul (hu j)).div_const _

theorem abs_integral_le_one {g : Ω → ℝ} (hg : ∀ ω, |g ω| ≤ 1) : |∫ ω, g ω ∂P| ≤ 1 := by
  have := norm_integral_le_of_norm_le_const (μ := P) (C := 1)
    (ae_of_all _ fun ω ↦ (Real.norm_eq_abs _).trans_le (hg ω))
  rwa [probReal_univ, mul_one, Real.norm_eq_abs] at this

variable {T : Ω → α} {G : Ω → EuclideanSpace ℝ (Fin d)} {χ : α → EuclideanSpace ℝ (Fin d)}

theorem sum_varianceCondExp_randomProjection (hK : 0 < K) (hT : Measurable T)
    (hG : Measurable G) (hχ : Measurable χ)
    (hGlaw : P.map G = stdGaussian (EuclideanSpace ℝ (Fin d))) (hind : IndepFun G T P)
    {f : α → EuclideanSpace ℝ (Fin N)} (hf : Measurable f) (hf1 : ∀ τ, ‖f τ‖ ≤ 1) :
    ∑ ε : Fin K × Fin N → Bool, ∑ a, varianceCondExp P
        (fun ω ↦ randomProjection ε (ofLp (f (T ω))) a) (fun ω ↦ χ (T ω) + G ω) =
      (Fintype.card (Fin K × Fin N → Bool) : ℝ) *
        varianceCondExp P (fun ω ↦ f (T ω)) (fun ω ↦ χ (T ω) + G ω) := by
  set γ := stdGaussian (EuclideanSpace ℝ (Fin d)) with hγ
  have hX : Measurable fun ω ↦ χ (T ω) := hχ.comp hT
  have hcoord : ∀ τ j, |f τ j| ≤ 1 := fun τ j ↦ abs_apply_le_of_norm_le (hf1 τ) j
  have hfj : ∀ j, Measurable fun τ ↦ f τ j := fun j ↦
    (EuclideanSpace.proj j).continuous.measurable.comp hf
  have hfi : ∀ j, Integrable (fun ω ↦ f (T ω) j) P := fun j ↦
    Integrable.of_bound ((hfj j).comp hT).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ (Real.norm_eq_abs _).trans_le (hcoord _ j))
  set u : Fin N → Ω → ℝ := fun j ω ↦ f (T ω) j - ∫ ω', f (T ω') j ∂P with hu
  have hum : ∀ j, Measurable (u j) := fun j ↦ ((hfj j).comp hT).sub measurable_const
  have hEj : ∀ j, |∫ ω', f (T ω') j ∂P| ≤ 1 := fun j ↦
    abs_integral_le_one fun ω' ↦ hcoord (T ω') j
  have huC : ∀ j ω, |u j ω| ≤ 2 := fun j ω ↦
    (abs_sub _ _).trans (by linarith [hcoord (T ω) j, hEj j])
  set D : EuclideanSpace ℝ (Fin d) → Fin N → ℝ := fun y j ↦
    likelihood P (fun ω ↦ χ (T ω)) (u j) y with hD
  set S := marginalDensity P (fun ω ↦ χ (T ω)) with hS
  have hQ : ∀ (ε : Fin K × Fin N → Bool) (a : Fin K),
      varianceCondExp P (fun ω ↦ randomProjection ε (ofLp (f (T ω))) a)
      (fun ω ↦ χ (T ω) + G ω) = ∫ y, randomProjection ε (D y) a ^ 2 / S y ∂γ := by
    intro ε a
    rw [varianceCondExp_real_eq hT hG hχ hGlaw hind
      (w := fun τ ↦ randomProjection ε (ofLp (f τ)) a)
      ((measurable_randomProjection ε a).comp hf)
      (fun τ ↦ abs_randomProjection_le hK ε (hcoord τ) a)]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    have e : (fun ω ↦ randomProjection ε (ofLp (f (T ω))) a -
        ∫ ω', randomProjection ε (ofLp (f (T ω'))) a ∂P) =
        fun ω ↦ randomProjection ε (fun j ↦ u j ω) a := by
      funext ω
      rw [integral_randomProjection ε (F := fun ω ↦ ofLp (f (T ω))) hfi a,
        ← randomProjection_sub]
    show likelihood P (fun ω ↦ χ (T ω)) (fun ω ↦ randomProjection ε (ofLp (f (T ω))) a -
        ∫ ω', randomProjection ε (ofLp (f (T ω'))) a ∂P) y ^ 2 / S y = _
    rw [e, likelihood_randomProjection hX ε hum huC a y]
  have hint : ∀ (ε : Fin K × Fin N → Bool) (a : Fin K),
      Integrable (fun y ↦ randomProjection ε (D y) a ^ 2 / S y) γ := by
    intro ε a
    refine (integrable_sq_likelihood_div (P := P) hX
      (u := fun ω ↦ randomProjection ε (fun j ↦ u j ω) a)
      (measurable_randomProjection_comp ε hum a)
      (fun ω ↦ abs_randomProjection_le hK ε (fun j ↦ huC j ω) a)).congr
      (ae_of_all _ fun y ↦ ?_)
    simp only
    rw [likelihood_randomProjection hX ε hum huC a y]
  have hDj : ∀ j, Integrable (fun y ↦ D y j ^ 2 / S y) γ := fun j ↦
    integrable_sq_likelihood_div hX (hum j) (huC j)
  simp_rw [hQ]
  rw [varianceCondExp_eq_sum hT hG hχ hGlaw hind hf hf1]
  have h1 : ∀ ε : Fin K × Fin N → Bool, ∑ a, ∫ y, randomProjection ε (D y) a ^ 2 / S y ∂γ =
      ∫ y, ∑ a, randomProjection ε (D y) a ^ 2 / S y ∂γ := fun ε ↦
    (integral_finsetSum _ fun a _ ↦ hint ε a).symm
  simp_rw [h1]
  rw [← integral_finsetSum _ fun ε _ ↦ integrable_finsetSum _ fun a _ ↦ hint ε a]
  have h2 : ∑ j, ∫ y, likelihood P (fun ω ↦ χ (T ω))
      (fun ω ↦ f (T ω) j - ∫ ω', f (T ω') j ∂P) y ^ 2 /
        marginalDensity P (fun ω ↦ χ (T ω)) y ∂γ = ∫ y, ∑ j, D y j ^ 2 / S y ∂γ :=
    (integral_finsetSum _ fun j _ ↦ hDj j).symm
  rw [h2, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp only
  have e : ∀ ε : Fin K × Fin N → Bool, ∑ a, randomProjection ε (D y) a ^ 2 / S y =
      (∑ a, randomProjection ε (D y) a ^ 2) / S y := fun ε ↦ (Finset.sum_div _ _ _).symm
  simp_rw [e]
  rw [← Finset.sum_div, sum_sum_sq_randomProjection (D y) hK, mul_div_assoc, Finset.sum_div]

theorem sum_integral_norm_sq_projectionVector (hK : 0 < K) (hT : Measurable T)
    {f : α → EuclideanSpace ℝ (Fin N)} (hf : Measurable f) (hf1 : ∀ τ, ‖f τ‖ ≤ 1) :
    ∑ ε : Fin K × Fin N → Bool, ∫ ω, ‖projectionVector ε (f (T ω))‖ ^ 2 ∂P =
      (Fintype.card (Fin K × Fin N → Bool) : ℝ) * ∫ ω, ‖f (T ω)‖ ^ 2 ∂P := by
  have hi : ∀ ε : Fin K × Fin N → Bool,
      Integrable (fun ω ↦ ‖projectionVector ε (f (T ω))‖ ^ 2) P := fun ε ↦
    Integrable.of_bound (((measurable_projectionVector ε).comp (hf.comp hT)).norm.pow_const
      2).aestronglyMeasurable ((√K * N) ^ 2) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_projectionVector_le hK ε (hf1 _)) 2)
  rw [← integral_finsetSum _ fun ε _ ↦ hi ε, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  simp only
  simp_rw [EuclideanSpace.real_norm_sq_eq, projectionVector_apply]
  exact sum_sum_sq_randomProjection _ hK

end B0142
