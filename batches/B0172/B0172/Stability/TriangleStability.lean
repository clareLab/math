module

public import B0172.Stability.ThreePointStability

@[expose] public section

namespace B0172

open Real
open scoped RealInnerProductSpace

variable {n : ℕ}

theorem exists_orthonormal_pair (hn : 2 ≤ n) :
    ∃ u v : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪u, v⟫ = 0 := by
  have ho := (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal
  exact ⟨_, _, ho.1 ⟨0, by omega⟩, ho.1 ⟨1, by omega⟩, ho.2 (by simp [Fin.ext_iff])⟩

theorem sum_norm_propellerPoint_sq {u v : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : ⟪u, v⟫ = 0) (c : ℝ) :
    ‖c • propellerPoint u v ((0 : Fin 3) : ℕ)‖ ^ 2 +
      ‖c • propellerPoint u v ((1 : Fin 3) : ℕ)‖ ^ 2 +
        ‖c • propellerPoint u v ((2 : Fin 3) : ℕ)‖ ^ 2 = 3 * c ^ 2 := by
  simp only [norm_smul, mul_pow, norm_propellerPoint hu hv huv, Real.norm_eq_abs, sq_abs]
  ring

theorem triangle_gram_bounds {s₀ s₁ s₂ c D G₀ G₁ G₀₁ : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (_hD0 : 0 ≤ D) (hD : D < 1 / 8388608)
    (hdev : (s₀ - c) ^ 2 + (s₁ - c) ^ 2 + (s₂ - c) ^ 2 ≤ 3 * D)
    (e0 : s₀ ^ 2 = G₀ + G₁ - 2 * G₀₁) (e1 : s₁ ^ 2 = G₀ + 4 * G₁ + 4 * G₀₁)
    (e2 : s₂ ^ 2 = 4 * G₀ + G₁ + 4 * G₀₁) :
    |G₀ - c ^ 2 / 3| ≤ 2 * √(3 * D) ∧ |G₁ - c ^ 2 / 3| ≤ 2 * √(3 * D) ∧
      |G₀₁ + c ^ 2 / 3 / 2| ≤ 2 * √(3 * D) ∧ √(3 * D) ≤ 1 / 1536 := by
  set ε := √(3 * D) with hε
  have hε0 : 0 ≤ ε := Real.sqrt_nonneg _
  have hε1 : ε ≤ 1 / 1536 := by
    rw [hε]
    calc √(3 * D) ≤ √((1 / 1536) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = 1 / 1536 := Real.sqrt_sq (by norm_num)
  have hdm : ∀ s : ℝ, (s - c) ^ 2 ≤ 3 * D → |s ^ 2 - c ^ 2| ≤ 3 * ε := by
    intro s hs
    have h1 : |s - c| ≤ ε := by
      rw [← Real.sqrt_sq_eq_abs, hε]; exact Real.sqrt_le_sqrt hs
    rw [show s ^ 2 - c ^ 2 = (s - c) * (s - c + 2 * c) by ring, abs_mul]
    have h2 : |s - c + 2 * c| ≤ ε + 2 * c := (abs_add_le _ _).trans (by
      rw [abs_of_nonneg (by positivity : 0 ≤ 2 * c)]; linarith)
    have h3 : |s - c| * |s - c + 2 * c| ≤ ε * (ε + 2 * c) :=
      mul_le_mul h1 h2 (abs_nonneg _) hε0
    have h4 : ε * (ε + 2 * c) ≤ ε * 3 := mul_le_mul_of_nonneg_left (by linarith) hε0
    linarith
  have q0 := sq_nonneg (s₀ - c)
  have q1 := sq_nonneg (s₁ - c)
  have q2 := sq_nonneg (s₂ - c)
  have t0 := hdm s₀ (by linarith)
  have t1 := hdm s₁ (by linarith)
  have t2 := hdm s₂ (by linarith)
  have g0 : G₀ - c ^ 2 / 3 = (2 * (s₀ ^ 2 - c ^ 2) + 2 * (s₂ ^ 2 - c ^ 2) -
      (s₁ ^ 2 - c ^ 2)) / 9 := by rw [e0, e1, e2]; ring
  have g1 : G₁ - c ^ 2 / 3 = (2 * (s₀ ^ 2 - c ^ 2) + 2 * (s₁ ^ 2 - c ^ 2) -
      (s₂ ^ 2 - c ^ 2)) / 9 := by rw [e0, e1, e2]; ring
  have g2 : G₀₁ + c ^ 2 / 3 / 2 = ((s₁ ^ 2 - c ^ 2) + (s₂ ^ 2 - c ^ 2) -
      5 * (s₀ ^ 2 - c ^ 2)) / 18 := by rw [e0, e1, e2]; ring
  rw [abs_le] at t0 t1 t2
  refine ⟨?_, ?_, ?_, hε1⟩ <;> [rw [g0]; rw [g1]; rw [g2]] <;> rw [abs_le] <;>
    constructor <;> linarith

theorem exists_propeller_near_triangle (hn : 2 ≤ n) {b₀ b₁ : EuclideanSpace ℝ (Fin n)}
    (hF : ‖b₀‖ ^ 2 + ‖b₁‖ ^ 2 + ‖-b₀ - b₁‖ ^ 2 ≤
      phi 0 / 2 * (‖b₀ - b₁‖ + ‖b₁ - (-b₀ - b₁)‖ + ‖(-b₀ - b₁) - b₀‖)) :
    ∃ u v : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪u, v⟫ = 0 ∧
      ‖b₀ - (√3 * phi 0 / 2) • propellerPoint u v ((0 : Fin 3) : ℕ)‖ ^ 2 +
        ‖b₁ - (√3 * phi 0 / 2) • propellerPoint u v ((1 : Fin 3) : ℕ)‖ ^ 2 +
        ‖(-b₀ - b₁) - (√3 * phi 0 / 2) • propellerPoint u v ((2 : Fin 3) : ℕ)‖ ^ 2 ≤
          2 ^ 25 * (9 / (8 * π) - (‖b₀‖ ^ 2 + ‖b₁‖ ^ 2 + ‖-b₀ - b₁‖ ^ 2)) := by
  obtain ⟨hφl, hφu⟩ := phi_zero_bounds
  have hφ0 := phi_pos 0
  set F := ‖b₀‖ ^ 2 + ‖b₁‖ ^ 2 + ‖-b₀ - b₁‖ ^ 2 with hF_def
  set c := 3 * phi 0 / 2 with hc_def
  have hc2 : c ^ 2 = 9 / (8 * π) := by rw [hc_def, div_pow, mul_pow, phi_zero_sq]; ring
  rw [← hc2]
  set s₀ := ‖b₀ - b₁‖
  set s₁ := ‖b₁ - (-b₀ - b₁)‖
  set s₂ := ‖(-b₀ - b₁) - b₀‖
  have hside := three_point_side_identity b₀ b₁
  have hdev : (s₀ - c) ^ 2 + (s₁ - c) ^ 2 + (s₂ - c) ^ 2 ≤ 3 * (c ^ 2 - F) := by
    have h1 : 2 * F / phi 0 ≤ s₀ + s₁ + s₂ := by
      rw [div_le_iff₀ hφ0]; linarith
    have h2 : c * (2 * F / phi 0) = 3 * F := by rw [hc_def]; field_simp
    nlinarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ c by positivity)]
  have hq0 := sq_nonneg (s₀ - c)
  have hq1 := sq_nonneg (s₁ - c)
  have hq2 := sq_nonneg (s₂ - c)
  have hD0 : 0 ≤ c ^ 2 - F := by linarith
  set K := c ^ 2 / 3 with hK_def
  have hK : 0 < K := by positivity
  have hK12 : 1 / 12 ≤ K := by rw [hK_def, hc_def]; nlinarith
  have hsqK : √K = √3 * phi 0 / 2 := by
    rw [hK_def, hc_def, show (3 * phi 0 / 2) ^ 2 / 3 = (√3 * phi 0 / 2) ^ 2 by
      rw [div_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring,
      Real.sqrt_sq (by positivity)]
  rcases le_or_gt (1 / 8388608) (c ^ 2 - F) with hbig | hsmall
  · obtain ⟨u, v, hu, hv, huv⟩ := exists_orthonormal_pair hn
    refine ⟨u, v, hu, hv, huv, ?_⟩
    have hp := sum_norm_propellerPoint_sq hu hv huv (√3 * phi 0 / 2)
    have hb : ∀ x y : EuclideanSpace ℝ (Fin n), ‖x - y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 :=
      fun x y ↦ by
        have h := norm_sub_le x y
        have h2 := mul_self_le_mul_self (norm_nonneg _) h
        nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
    have h3 : (√3 * phi 0 / 2) ^ 2 = c ^ 2 / 3 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), hc_def]; ring
    have hc1 : c ^ 2 ≤ 9 / 16 := by rw [hc_def]; nlinarith
    have hF1 : F ≤ c ^ 2 := by linarith
    have a0 := hb b₀ ((√3 * phi 0 / 2) • propellerPoint u v ((0 : Fin 3) : ℕ))
    have a1 := hb b₁ ((√3 * phi 0 / 2) • propellerPoint u v ((1 : Fin 3) : ℕ))
    have a2 := hb (-b₀ - b₁) ((√3 * phi 0 / 2) • propellerPoint u v ((2 : Fin 3) : ℕ))
    linarith
  · have hc1 : c ≤ 1 := by rw [hc_def]; linarith
    have e0 : s₀ ^ 2 = ‖b₀‖ ^ 2 + ‖b₁‖ ^ 2 - 2 * ⟪b₀, b₁⟫ := by
      rw [norm_sub_sq_real]; ring
    have e1 : s₁ ^ 2 = ‖b₀‖ ^ 2 + 4 * ‖b₁‖ ^ 2 + 4 * ⟪b₀, b₁⟫ := by
      simp only [s₁, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
        inner_neg_left, inner_neg_right, real_inner_comm b₀ b₁]
      ring
    have e2 : s₂ ^ 2 = 4 * ‖b₀‖ ^ 2 + ‖b₁‖ ^ 2 + 4 * ⟪b₀, b₁⟫ := by
      simp only [s₂, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
        inner_neg_left, inner_neg_right, real_inner_comm b₀ b₁]
      ring
    obtain ⟨b0, b1, b2, hε1⟩ := triangle_gram_bounds (by positivity) hc1 hD0 hsmall hdev
      e0 e1 e2
    have hrK : 2 * √(3 * (c ^ 2 - F)) ≤ K / 64 := by linarith
    obtain ⟨u, v, hu, hv, huv, hdist⟩ := exists_frame_near_three hK b0 b1 b2 hrK
    refine ⟨u, v, hu, hv, huv, ?_⟩
    rw [← hsqK]
    refine hdist.trans ?_
    have hε2 : √(3 * (c ^ 2 - F)) ^ 2 = 3 * (c ^ 2 - F) := Real.sq_sqrt (by linarith)
    rw [mul_pow, hε2, div_mul_eq_mul_div, div_le_iff₀ hK]
    have h1 : 1800 * (2 ^ 2 * (3 * (c ^ 2 - F))) ≤ 2 ^ 25 * (c ^ 2 - F) * (1 / 12) := by
      linarith only [hD0]
    have h2 : 2 ^ 25 * (c ^ 2 - F) * (1 / 12) ≤ 2 ^ 25 * (c ^ 2 - F) * K :=
      mul_le_mul_of_nonneg_left hK12 (by positivity)
    linarith only [h1, h2]

end B0172
