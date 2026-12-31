module

public import B0197.Heis.Dilation
public import B0197.Heis.Lattice

@[expose] public section

namespace B0197

open Statements

noncomputable section

variable {k : ℕ}

theorem ballsEmbedUniformly_of_ball (hk : 0 < k) {X : Type*} [NormedAddCommGroup X] {r : ℝ}
    (hr : 0 < r) (h : ∃ f : {g : Heis k // heisDist 1 g < r} → X,
      IsBiLipschitzEmbedding (fun g h => heisDist g.1 h.1) f) : BallsEmbedUniformly k X := by
  obtain ⟨f, c, C, hc, hf⟩ := h
  have hK : (0 : ℝ) < 2 * k + 10 := by positivity
  refine ⟨max C 0 * (2 * k + 10) / c, fun R => ?_⟩
  set ε : ℝ := r / (R + 1)
  have hε : 0 < ε := by positivity
  have hball : ∀ g : lattice k, wordDist 1 g ≤ R → heisDist 1 (dilation ε (g : Heis k)) < r := by
    intro g hg
    rw [← dilation_one ε, heisDist_dilation hk hε]
    have h1 := heisDist_le_wordDist 1 g
    have h2 : (wordDist 1 g : ℝ) ≤ R := by exact_mod_cast hg
    have h3 : heisDist ((1 : lattice k) : Heis k) g = heisDist 1 (g : Heis k) := rfl
    rw [h3] at h1
    have h4 : ε * R < r := by
      simp only [ε]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    have := heisDist_nonneg 1 (g : Heis k)
    nlinarith
  set F : lattice k → X := fun g =>
    if hg : heisDist 1 (dilation ε (g : Heis k)) < r then f ⟨_, hg⟩ else 0
  refine ⟨F, c * ε / (2 * k + 10), by positivity, fun g g' hg hg' => ?_⟩
  have hFg : F g = f ⟨_, hball g hg⟩ := by simp [F, hball g hg]
  have hFg' : F g' = f ⟨_, hball g' hg'⟩ := by simp [F, hball g' hg']
  rw [hFg, hFg']
  obtain ⟨h1, h2⟩ := hf ⟨_, hball g hg⟩ ⟨_, hball g' hg'⟩
  simp only [heisDist_dilation hk hε] at h1 h2
  have e1 := heisDist_le_wordDist g g'
  have e2 := wordDist_le_heisDist hk g g'
  have hD := heisDist_nonneg (g : Heis k) g'
  refine ⟨?_, ?_⟩
  · have h3 := mul_le_mul_of_nonneg_left e2 (show 0 ≤ c * ε / (2 * k + 10) by positivity)
    have e : c * ε / (2 * k + 10) * ((2 * k + 10) * heisDist (g : Heis k) g') =
        c * (ε * heisDist (g : Heis k) g') := by
      field_simp
    linarith
  · have h3 := mul_le_mul_of_nonneg_right (le_max_left C 0) (mul_nonneg hε.le hD)
    have h4 := mul_le_mul_of_nonneg_left e1 (mul_nonneg (le_max_right C 0) hε.le)
    have e : max C 0 * (2 * k + 10) / c * (c * ε / (2 * k + 10)) * (wordDist g g' : ℝ) =
        max C 0 * ε * wordDist g g' := by
      field_simp
    nlinarith

end

end B0197
