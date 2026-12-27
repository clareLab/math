module

public import B0142.Limit.Moments
public import B0142.Quantile.Affine
public import B0142.Quantile.Convex

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Real Set Filter Topology WithLp
open scoped ENNReal

variable {d : ℕ}

theorem convexOn_quantile_normalCDF_stdGaussian {Ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΨ : ConvexOn ℝ univ Ψ) (hc : Continuous Ψ) :
    ConvexOn ℝ univ (fun z ↦
      quantile ((stdGaussian (EuclideanSpace ℝ (Fin d))).map Ψ) (normalCDF z)) := by
  have ht : Continuous (toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) := by fun_prop
  have hΨ' : ConvexOn ℝ univ (fun x : Fin d → ℝ ↦ Ψ (toLp 2 x)) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have h := hΨ.2 (mem_univ (toLp 2 x)) (mem_univ (toLp 2 y)) ha hb hab
    simpa only [WithLp.toLp_add, WithLp.toLp_smul] using h
  have h := convexOn_quantile_normalCDF hΨ' (hc.comp ht)
  rw [← map_pi_eq_stdGaussian, Measure.map_map hc.measurable ht.measurable]
  exact h

theorem convexOn_quantile_normalCDF_stdGaussian_affine {Ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΨ : ConvexOn ℝ univ Ψ) (hc : Continuous Ψ) {α : ℝ} (hα : 0 < α) (β : ℝ) :
    ConvexOn ℝ univ (fun z ↦ quantile ((stdGaussian (EuclideanSpace ℝ (Fin d))).map
      fun x ↦ α * Ψ x + β) (normalCDF z)) := by
  have h := convexOn_quantile_normalCDF_map_affine hα β
    (convexOn_quantile_normalCDF_stdGaussian hΨ hc)
  rwa [Measure.map_map (by fun_prop) hc.measurable] at h

theorem convexOn_of_convexOn_log {E : Type*} [AddCommGroup E] [Module ℝ E] {M : E → ℝ}
    (hpos : ∀ x, 0 < M x) (hlog : ConvexOn ℝ univ fun x ↦ log (M x)) : ConvexOn ℝ univ M := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h1 := hlog.2 (mem_univ x) (mem_univ y) ha hb hab
  have h2 := convexOn_exp.2 (mem_univ (log (M x))) (mem_univ (log (M y))) ha hb hab
  simp only [smul_eq_mul] at h1 h2 ⊢
  rw [exp_log (hpos x), exp_log (hpos y)] at h2
  calc M (a • x + b • y) = exp (log (M (a • x + b • y))) := (exp_log (hpos _)).symm
    _ ≤ exp (a * log (M x) + b * log (M y)) := exp_le_exp.2 h1
    _ ≤ a * M x + b * M y := h2

theorem convexOn_sum_mul {E ι : Type*} [AddCommGroup E] [Module ℝ E] (s : Finset ι)
    {c : ι → ℝ} {f : ι → E → ℝ} (hc : ∀ i, 0 ≤ c i) (hf : ∀ i, ConvexOn ℝ univ (f i)) :
    ConvexOn ℝ univ (fun x ↦ ∑ i ∈ s, c i * f i x) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h := (hf i).2 (mem_univ x) (mem_univ y) ha hb hab
  simp only [smul_eq_mul] at h
  nlinarith [mul_le_mul_of_nonneg_left h (hc i)]

theorem abs_log_one_add_sub_le {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |log (1 + x) - x + x ^ 2 / 2| ≤ 2 * |x| ^ 3 := by
  have h := abs_log_one_sub_le (x := -x) (by rwa [abs_neg])
  rw [abs_neg] at h
  convert h using 2
  ring_nf

theorem mul_sq_cutoff_le {ψ : ℝ → ℝ} (hψ1 : ∀ s, 0 < s → s ≤ 2 → (s - 1) ^ 2 / 4 ≤ ψ s)
    (hψ2 : ∀ s, 2 ≤ s → s / 8 ≤ ψ s)
    (hψ3 : ∀ s, |s - 1| ≤ 1 / 2 → |ψ s - (s - 1) ^ 2 / 2| ≤ 4 * |s - 1| ^ 3)
    {s τ K : ℝ} (hs : 0 < s) (hτ : 0 < τ) (hK : 0 ≤ K) (hKτ : (K + 1) * τ ^ 2 ≤ 1 / 2) :
    (1 / 2 - 4 * ((K + 1) * τ ^ 2)) * (((min s 2 - 1) / τ ^ 2) ^ 2 *
      max 0 (min 1 (K + 1 - |(min s 2 - 1) / τ ^ 2|))) ≤ ψ s / τ ^ 4 := by
  set u := (min s 2 - 1) / τ ^ 2 with hu
  have hψ0 := nonneg_of_divergence_bounds hψ1 hψ2 hs
  have hτ2 : 0 < τ ^ 2 := by positivity
  have hR : 0 ≤ ψ s / τ ^ 4 := by positivity
  rcases le_total (K + 1) |u| with h | h
  · have : max 0 (min 1 (K + 1 - |u|)) = 0 :=
      max_eq_left (le_trans (min_le_right _ _) (by linarith))
    rw [this, mul_zero, mul_zero]
    exact hR
  have hs2 : s ≤ 2 := by
    by_contra hs2
    push Not at hs2
    have hu' : u = 1 / τ ^ 2 := by rw [hu, min_eq_right hs2.le]; norm_num
    have : 2 * (K + 1) ≤ 1 / τ ^ 2 := by
      rw [le_div_iff₀ hτ2]
      linarith
    rw [hu', abs_of_pos (by positivity)] at h
    linarith
  have hσ : s - 1 = τ ^ 2 * u := by
    rw [hu, min_eq_left hs2]
    field_simp
  have habs : |s - 1| ≤ (K + 1) * τ ^ 2 := by
    rw [hσ, abs_mul, abs_of_pos hτ2]
    nlinarith
  have h3 := hψ3 s (habs.trans hKτ)
  have hcube : |s - 1| ^ 3 ≤ (K + 1) * τ ^ 2 * (s - 1) ^ 2 := by
    have e : |s - 1| ^ 3 = |s - 1| * (s - 1) ^ 2 := by rw [← sq_abs (s - 1)]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right habs (sq_nonneg _)
  have hlow : (s - 1) ^ 2 * (1 / 2 - 4 * ((K + 1) * τ ^ 2)) ≤ ψ s := by
    have := (abs_le.1 h3).1
    nlinarith
  have hθ0 : 0 ≤ max 0 (min 1 (K + 1 - |u|)) := le_max_left _ _
  have hθ1 : max 0 (min 1 (K + 1 - |u|)) ≤ 1 := max_le (by norm_num) (min_le_left _ _)
  rw [le_div_iff₀ (by positivity)]
  have e : (s - 1) ^ 2 = τ ^ 4 * u ^ 2 := by rw [hσ]; ring
  rw [e] at hlow
  rcases le_total 0 (1 / 2 - 4 * ((K + 1) * τ ^ 2)) with hc | hc
  · have : (1 / 2 - 4 * ((K + 1) * τ ^ 2)) * (u ^ 2 * max 0 (min 1 (K + 1 - |u|))) ≤
        (1 / 2 - 4 * ((K + 1) * τ ^ 2)) * u ^ 2 := by
      have := mul_le_mul_of_nonneg_left hθ1 (sq_nonneg u)
      nlinarith
    nlinarith [pow_pos hτ 4]
  · have : (1 / 2 - 4 * ((K + 1) * τ ^ 2)) * (u ^ 2 * max 0 (min 1 (K + 1 - |u|))) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hc (mul_nonneg (sq_nonneg _) hθ0)
    nlinarith [pow_pos hτ 4]

theorem abs_mul_sub_mul_le {S Mi Mj pi pj : ℝ} (hS : 0 < S) (hi0 : 0 ≤ Mi) (hiS : Mi ≤ S)
    (hj0 : 0 ≤ Mj) (hjS : Mj ≤ S) (hpi0 : 0 ≤ pi) (hpi1 : pi ≤ 1) (hpj0 : 0 ≤ pj)
    (hpj1 : pj ≤ 1) :
    |S * (Mi / S - pi) * (Mj / S - pj) - (Mi - pi) * (Mj - pj)| ≤
      |S - 1| * (2 * |Mi - pi| + |Mj - pj|) + 4 * (S - 1) ^ 2 := by
  set qi := Mi / S
  set qj := Mj / S
  set σ := S - 1
  have hqi0 : 0 ≤ qi := div_nonneg hi0 hS.le
  have hqi1 : qi ≤ 1 := (div_le_one hS).2 hiS
  have hqj0 : 0 ≤ qj := div_nonneg hj0 hS.le
  have hqj1 : qj ≤ 1 := (div_le_one hS).2 hjS
  have hMi : Mi = S * qi := by simp only [qi]; field_simp
  have hMj : Mj = S * qj := by simp only [qj]; field_simp
  have hS' : S = 1 + σ := by simp only [σ]; ring
  have ci1 : |qi - pi| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  have cj1 : |qj - pj| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  have hai : |qi - pi| ≤ |Mi - pi| + |σ| := by
    have : qi - pi = (Mi - pi) - qi * σ := by rw [hMi, hS']; ring
    rw [this]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hqi0]
    nlinarith [abs_nonneg σ]
  have haj : |qj - pj| ≤ |Mj - pj| + |σ| := by
    have : qj - pj = (Mj - pj) - qj * σ := by rw [hMj, hS']; ring
    rw [this]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hqj0]
    nlinarith [abs_nonneg σ]
  have e : S * (qi - pi) * (qj - pj) - (Mi - pi) * (Mj - pj) =
      σ * ((qi - pi) * (qj - pj)) - σ * ((qi - pi) * qj) - σ * (qi * (qj - pj)) -
        qi * qj * σ ^ 2 := by
    rw [hMi, hMj, hS']
    ring
  rw [e]
  have t1 : |σ * ((qi - pi) * (qj - pj))| ≤ |σ| * |qi - pi| := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _) cj1) (abs_nonneg _)
  have t2 : |σ * ((qi - pi) * qj)| ≤ |σ| * |qi - pi| := by
    rw [abs_mul, abs_mul, abs_of_nonneg hqj0]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _) hqj1) (abs_nonneg _)
  have t3 : |σ * (qi * (qj - pj))| ≤ |σ| * |qj - pj| := by
    rw [abs_mul, abs_mul, abs_of_nonneg hqi0]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) hqi1) (abs_nonneg _)
  have t4 : |qi * qj * σ ^ 2| ≤ σ ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg σ), abs_of_nonneg (mul_nonneg hqi0 hqj0)]
    exact mul_le_of_le_one_left (sq_nonneg σ) (by nlinarith)
  have hsum := (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
    (add_le_add ((abs_sub _ _).trans (add_le_add t1 t2)) t3)) t4)
  have hσ2 : σ ^ 2 = |σ| * |σ| := by rw [← sq_abs, sq]
  nlinarith [abs_nonneg σ, mul_le_mul_of_nonneg_left hai (abs_nonneg σ),
    mul_le_mul_of_nonneg_left haj (abs_nonneg σ)]

end B0142
