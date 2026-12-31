module

public import B0197.Approximation.RectangleWeight

@[expose] public section

namespace B0197

open Statements MeasureTheory Filter Topology Set Metric
open scoped ENNReal

noncomputable section

variable {k l : ℕ}

theorem zero_mem_testBall : (0 : Test k) ∈ testBall k :=
  ⟨0, le_rfl, by simp [testNormSq], fun g p => by simp [synthesis]⟩

theorem exists_norming_test (x : lp (fun _ : testBall k => ℝ) ⊤) {η : ℝ} (hη : 0 < η) :
    ∃ a : testBall k, ‖x‖ - η ≤ |x a| := by
  have : Nonempty (testBall k) := ⟨⟨0, zero_mem_testBall⟩⟩
  have hbdd : BddAbove (range fun a : testBall k => ‖x a‖) :=
    ⟨‖x‖, by
      rintro _ ⟨a, rfl⟩
      exact lp.norm_apply_le_norm (by simp) x a⟩
  obtain ⟨a, ha⟩ := exists_lt_of_lt_ciSup (f := fun a : testBall k => ‖x a‖)
    (show ‖x‖ - η < ⨆ a, ‖x a‖ by rw [← lp.norm_eq_ciSup]; linarith)
  exact ⟨a, ((Real.norm_eq_abs _) ▸ ha).le⟩

theorem abs_apply_le_norm (x : lp (fun _ : testBall k => ℝ) ⊤) (a : testBall k) :
    |x a| ≤ ‖x‖ :=
  (Real.norm_eq_abs _).symm.trans_le (lp.norm_apply_le_norm (by simp) x a)

variable [Fact (0 < l)]

theorem heisDist_mul_dilation_central (g : Heis l) {t : ℝ} (ht : 0 < t) :
    heisDist g (g * dilation t ⟨0, 0, 1⟩) = t * heisDist (1 : Heis l) ⟨0, 0, 1⟩ := by
  have h1 : heisDist g (g * dilation t ⟨0, 0, 1⟩) =
      heisDist (1 : Heis l) (dilation t ⟨0, 0, 1⟩) := by
    have h := heisDist_mul_left g 1 (dilation t ⟨0, 0, 1⟩)
    rwa [mul_one] at h
  rw [h1, ← dilation_one t, heisDist_dilation Fact.out ht, dilation_one]

theorem abs_average_apply_ge {f : Heis l → lp (fun _ : testBall k => ℝ) ⊤} {B : Set (Heis l)}
    {L A : ℝ} (hL : 0 ≤ L) (hup : ∀ g ∈ B, ∀ h ∈ B, ‖f g - f h‖ ≤ L * heisDist g h + A)
    (hlow : ∀ g ∈ B, ∀ h ∈ B, heisDist g h - A ≤ ‖f g - f h‖)
    {ζ : Heis l → ℝ} (hζ : Continuous ζ) (hζs : HasCompactSupport ζ) (hζ0 : ∀ u, 0 ≤ ζ u)
    (hζ1 : ∫ u, ζ u = 1) {ρ : ℝ} (hρ : ∀ u ∈ tsupport ζ, heisDist 1 u ≤ ρ)
    (g₀ g' : Heis l) {t : ℝ} (ht : 0 < t) (hg' : heisDist g₀ g' ≤ t * ρ)
    (hB : ∀ u ∈ tsupport ζ, g₀ * dilation t u ∈ B ∧ g₀ * dilation t (u * ⟨0, 0, 1⟩) ∈ B)
    (hB' : g' ∈ B ∧ g' * dilation t ⟨0, 0, 1⟩ ∈ B)
    (hcont : ∀ u ∈ tsupport ζ, ContinuousAt (fun u => f (g₀ * dilation t (u * ⟨0, 0, 1⟩)) -
      f (g₀ * dilation t u)) u)
    (a : testBall k) {η : ℝ}
    (ha : ‖t⁻¹ • (f (g' * dilation t ⟨0, 0, 1⟩) - f g')‖ - η ≤
      |(t⁻¹ • (f (g' * dilation t ⟨0, 0, 1⟩) - f g')) a|) :
    heisDist (1 : Heis l) ⟨0, 0, 1⟩ - η - A / t - 2 * (L * (2 * (t * ρ)) + A) / t ≤
      |(t⁻¹ • ∫ u, ζ u • (f (g₀ * dilation t (u * ⟨0, 0, 1⟩)) - f (g₀ * dilation t u))) a| := by
  set Dv := t⁻¹ • ∫ u, ζ u • (f (g₀ * dilation t (u * ⟨0, 0, 1⟩)) - f (g₀ * dilation t u))
  set Fv := t⁻¹ • (f (g' * dilation t ⟨0, 0, 1⟩) - f g')
  have hdiff := norm_average_sub_le hL hup hζ hζs hζ0 hζ1 hρ g₀ g' ht 1 hB hB' hcont
  have hdiff' : ‖Dv - Fv‖ ≤ 2 * (L * (2 * (t * ρ)) + A) / t := by
    refine hdiff.trans (div_le_div_of_nonneg_right ?_ ht.le)
    have : heisDist g₀ g' + t * ρ ≤ 2 * (t * ρ) := by linarith
    nlinarith
  have hF : heisDist (1 : Heis l) ⟨0, 0, 1⟩ - A / t ≤ ‖Fv‖ := by
    have h1 := hlow _ hB'.2 _ hB'.1
    rw [heisDist_comm, heisDist_mul_dilation_central g' ht] at h1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 ht)]
    have h2 : heisDist (1 : Heis l) ⟨0, 0, 1⟩ - A / t =
        t⁻¹ * (t * heisDist (1 : Heis l) ⟨0, 0, 1⟩ - A) := by
      field_simp
    rw [h2]
    exact mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 ht.le)
  have hDF : |(Dv - Fv) a| ≤ ‖Dv - Fv‖ := abs_apply_le_norm _ a
  have hsplit : (Dv - Fv) a = Dv a - Fv a := rfl
  rw [hsplit] at hDF
  have h3 : |Fv a| - |Dv a| ≤ |Dv a - Fv a| := by
    rw [abs_sub_comm]
    exact abs_sub_abs_le_abs_sub _ _
  linarith

end

end B0197
