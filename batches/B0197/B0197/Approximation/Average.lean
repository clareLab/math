module

public import B0197.Approximation.RectangleLift

@[expose] public section

namespace B0197

open Statements MeasureTheory Filter Topology Set

noncomputable section

variable {l : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem continuous_smul_of_continuousAt {ζ : Heis l → ℝ} (hζ : Continuous ζ) {F : Heis l → X}
    (hF : ∀ u ∈ tsupport ζ, ContinuousAt F u) : Continuous fun u => ζ u • F u := by
  refine continuous_iff_continuousAt.2 fun u => ?_
  by_cases hu : u ∈ tsupport ζ
  · exact hζ.continuousAt.smul (hF u hu)
  · have h : (fun _ => (0 : X)) =ᶠ[𝓝 u] fun w => ζ w • F w := by
      filter_upwards [(isClosed_tsupport ζ).isOpen_compl.mem_nhds hu] with w hw
      rw [image_eq_zero_of_notMem_tsupport hw, zero_smul]
    exact continuousAt_const.congr h

theorem dilation_central (t z : ℝ) : dilation t (⟨0, 0, z⟩ : Heis l) = ⟨0, 0, t ^ 2 * z⟩ := by
  ext i <;> simp [dilation]

theorem norm_average_sub_le [Fact (0 < l)] [CompleteSpace X] {f : Heis l → X} {B : Set (Heis l)}
    {L A : ℝ}
    (hL : 0 ≤ L) (hup : ∀ g ∈ B, ∀ h ∈ B, ‖f g - f h‖ ≤ L * heisDist g h + A)
    {ζ : Heis l → ℝ} (hζ : Continuous ζ) (hζs : HasCompactSupport ζ) (hζ0 : ∀ u, 0 ≤ ζ u)
    (hζ1 : ∫ u, ζ u = 1) {ρ : ℝ} (hρ : ∀ u ∈ tsupport ζ, heisDist 1 u ≤ ρ)
    (g₀ g' : Heis l) {t : ℝ} (ht : 0 < t) (z : ℝ)
    (hB : ∀ u ∈ tsupport ζ, g₀ * dilation t u ∈ B ∧ g₀ * dilation t (u * ⟨0, 0, z⟩) ∈ B)
    (hB' : g' ∈ B ∧ g' * dilation t ⟨0, 0, z⟩ ∈ B)
    (hcont : ∀ u ∈ tsupport ζ, ContinuousAt (fun u => f (g₀ * dilation t (u * ⟨0, 0, z⟩)) -
      f (g₀ * dilation t u)) u) :
    ‖t⁻¹ • (∫ u, ζ u • (f (g₀ * dilation t (u * ⟨0, 0, z⟩)) - f (g₀ * dilation t u))) -
      t⁻¹ • (f (g' * dilation t ⟨0, 0, z⟩) - f g')‖ ≤
        2 * (L * (heisDist g₀ g' + t * ρ) + A) / t := by
  have hl : 0 < l := Fact.out
  set c := f (g' * dilation t ⟨0, 0, z⟩) - f g' with hc
  set K := 2 * (L * (heisDist g₀ g' + t * ρ) + A) with hK
  have hζi : Integrable ζ := hζ.integrable_of_hasCompactSupport hζs
  have key : ∀ F : Heis l → X, Integrable (fun u => ζ u • F u) →
      (∀ u ∈ tsupport ζ, ‖F u - c‖ ≤ K) → ‖t⁻¹ • (∫ u, ζ u • F u) - t⁻¹ • c‖ ≤ K / t := by
    intro F hFi hFb
    have e : (∫ u, ζ u • F u) - c = ∫ u, ζ u • (F u - c) := by
      have h1 : (fun u => ζ u • (F u - c)) = fun u => ζ u • F u - ζ u • c :=
        funext fun u => smul_sub _ _ _
      rw [h1, integral_sub hFi (hζi.smul_const c), integral_smul_const, hζ1, one_smul]
    rw [← smul_sub, e, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ht, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 ht.le)
    calc ‖∫ u, ζ u • (F u - c)‖ ≤ ∫ u, ζ u * K :=
          norm_integral_le_of_norm_le (hζi.mul_const K) (Eventually.of_forall fun u => by
            by_cases hu : u ∈ tsupport ζ
            · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hζ0 u)]
              exact mul_le_mul_of_nonneg_left (hFb u hu) (hζ0 u)
            · rw [image_eq_zero_of_notMem_tsupport hu]
              simp)
      _ = K := by rw [integral_mul_const, hζ1, one_mul]
  refine key _ ((continuous_smul_of_continuousAt hζ hcont).integrable_of_hasCompactSupport
    hζs.smul_right) fun u hu => ?_
  obtain ⟨ha₀, ha₁⟩ := hB u hu
  have e1 : g₀ * dilation t (u * ⟨0, 0, z⟩) = g₀ * dilation t u * ⟨0, 0, t ^ 2 * z⟩ := by
    rw [dilation_mul, dilation_central, mul_assoc]
  have e2 : heisDist (g₀ * dilation t (u * ⟨0, 0, z⟩)) (g' * dilation t ⟨0, 0, z⟩) =
      heisDist (g₀ * dilation t u) g' := by
    rw [e1, dilation_central, heisDist_mul_central]
  have e3 : heisDist (g₀ * dilation t u) g₀ = t * heisDist 1 u := by
    rw [heisDist_comm, heisDist_eq_one_left, inv_mul_cancel_left]
    have h := heisDist_dilation hl ht 1 u
    rwa [dilation_one] at h
  have h1 := hup _ ha₁ _ hB'.2
  have h2 := hup _ ha₀ _ hB'.1
  have h3 := heisDist_triangle hl (g₀ * dilation t u) g₀ g'
  have h4 := hρ u hu
  rw [e2] at h1
  calc ‖f (g₀ * dilation t (u * ⟨0, 0, z⟩)) - f (g₀ * dilation t u) - c‖
      = ‖(f (g₀ * dilation t (u * ⟨0, 0, z⟩)) - f (g' * dilation t ⟨0, 0, z⟩)) -
          (f (g₀ * dilation t u) - f g')‖ := by rw [hc]; congr 1; abel
    _ ≤ ‖f (g₀ * dilation t (u * ⟨0, 0, z⟩)) - f (g' * dilation t ⟨0, 0, z⟩)‖ +
          ‖f (g₀ * dilation t u) - f g'‖ := norm_sub_le _ _
    _ ≤ K := by
        rw [hK]
        have h5 : L * heisDist (g₀ * dilation t u) g' ≤ L * (heisDist g₀ g' + t * ρ) := by
          refine mul_le_mul_of_nonneg_left ?_ hL
          rw [e3] at h3
          nlinarith
        linarith

end

end B0197
