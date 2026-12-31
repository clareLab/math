module

public import B0197.Heis.LatticeInclusion

@[expose] public section

namespace B0197

open Statements

noncomputable section

variable {k : ℕ}

theorem groupEmbeds_of_succ (hk : 0 < k) {X : Type*} [NormedAddCommGroup X]
    (h : GroupEmbeds (k + 1) X) : GroupEmbeds k X := by
  obtain ⟨f, c, C, hc, hf⟩ := h
  refine ⟨fun g => f (inclusion 1 g), c / 3, max C 0, by positivity, fun g g' => ?_⟩
  obtain ⟨h1, h2⟩ := hf (inclusion 1 g) (inclusion 1 g')
  have e1 := heisDist_inclusion_le hk 1 g g'
  have e2 := heisDist_le_three_inclusion hk 1 g g'
  have hD := heisDist_nonneg (inclusion 1 g) (inclusion 1 g')
  refine ⟨?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left e2 hc.le
    linarith
  · have h3 := mul_le_mul_of_nonneg_right (le_max_left C 0) hD
    have h4 := mul_le_mul_of_nonneg_left e1 (le_max_right C 0)
    linarith

theorem latticeEmbeds_of_succ (hk : 0 < k) {X : Type*} [NormedAddCommGroup X]
    (h : LatticeEmbeds (k + 1) X) : LatticeEmbeds k X := by
  obtain ⟨f, c, C, hc, hf⟩ := h
  have hK : (0 : ℝ) < 3 * (2 * k + 10) := by positivity
  refine ⟨fun g => f (latticeInclusion 1 g), c / (3 * (2 * k + 10)), max C 0,
    div_pos hc hK, fun g g' => ?_⟩
  have h1 : c * (wordDist (latticeInclusion 1 g) (latticeInclusion 1 g') : ℝ) ≤
      ‖f (latticeInclusion 1 g) - f (latticeInclusion 1 g')‖ :=
    (hf (latticeInclusion 1 g) (latticeInclusion 1 g')).1
  have h2 : ‖f (latticeInclusion 1 g) - f (latticeInclusion 1 g')‖ ≤
      C * (wordDist (latticeInclusion 1 g) (latticeInclusion 1 g') : ℝ) :=
    (hf (latticeInclusion 1 g) (latticeInclusion 1 g')).2
  have e1 : (wordDist (latticeInclusion 1 g) (latticeInclusion 1 g') : ℝ) ≤ wordDist g g' := by
    exact_mod_cast wordDist_latticeInclusion_le 1 g g'
  have e2 := wordDist_le_latticeInclusion hk 1 g g'
  have hD : (0 : ℝ) ≤ wordDist (latticeInclusion 1 g) (latticeInclusion 1 g') := by positivity
  show c / (3 * (2 * k + 10)) * (wordDist g g' : ℝ) ≤
      ‖f (latticeInclusion 1 g) - f (latticeInclusion 1 g')‖ ∧
    ‖f (latticeInclusion 1 g) - f (latticeInclusion 1 g')‖ ≤ max C 0 * (wordDist g g' : ℝ)
  refine ⟨?_, ?_⟩
  · have h3 := mul_le_mul_of_nonneg_left e2 (div_pos hc hK).le
    have e : c / (3 * (2 * k + 10)) *
        (3 * (2 * k + 10) * (wordDist (latticeInclusion 1 g) (latticeInclusion 1 g') : ℝ)) =
        c * wordDist (latticeInclusion 1 g) (latticeInclusion 1 g') := by
      field_simp
    linarith
  · have h3 := mul_le_mul_of_nonneg_right (le_max_left C 0) hD
    have h4 := mul_le_mul_of_nonneg_left e1 (le_max_right C 0)
    linarith

theorem ballsEmbedUniformly_of_succ (hk : 0 < k) {X : Type*} [NormedAddCommGroup X]
    (h : BallsEmbedUniformly (k + 1) X) : BallsEmbedUniformly k X := by
  obtain ⟨C, hC⟩ := h
  have hK : (0 : ℝ) < 3 * (2 * k + 10) := by positivity
  refine ⟨max C 0 * (3 * (2 * k + 10)), fun R => ?_⟩
  obtain ⟨f, s, hs, hf⟩ := hC R
  refine ⟨fun g => f (latticeInclusion 1 g), s / (3 * (2 * k + 10)), div_pos hs hK,
    fun g g' hg hg' => ?_⟩
  have hR : ∀ p : lattice k, wordDist 1 p ≤ R → wordDist 1 (latticeInclusion 1 p) ≤ R := by
    intro p hp
    have := wordDist_latticeInclusion_le 1 1 p
    rw [latticeInclusion_one] at this
    exact this.trans hp
  obtain ⟨h1, h2⟩ := hf _ _ (hR g hg) (hR g' hg')
  have e1 : (wordDist (latticeInclusion 1 g) (latticeInclusion 1 g') : ℝ) ≤ wordDist g g' := by
    exact_mod_cast wordDist_latticeInclusion_le 1 g g'
  have e2 := wordDist_le_latticeInclusion hk 1 g g'
  have hD : (0 : ℝ) ≤ wordDist (latticeInclusion 1 g) (latticeInclusion 1 g') := by positivity
  refine ⟨?_, ?_⟩
  · have h3 := mul_le_mul_of_nonneg_left e2 (div_pos hs hK).le
    have e : s / (3 * (2 * k + 10)) *
        (3 * (2 * k + 10) * (wordDist (latticeInclusion 1 g) (latticeInclusion 1 g') : ℝ)) =
        s * wordDist (latticeInclusion 1 g) (latticeInclusion 1 g') := by
      field_simp
    linarith
  · have h3 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left C 0) hs.le) hD
    have h4 := mul_le_mul_of_nonneg_left e1 (mul_nonneg (le_max_right C 0) hs.le)
    have e : max C 0 * (3 * (2 * k + 10)) * (s / (3 * (2 * k + 10))) * (wordDist g g' : ℝ) =
        max C 0 * s * wordDist g g' := by
      field_simp
    linarith

theorem ballDistortionLE_of_add (hk : 0 < k) (m : ℕ) {X : Type*} [NormedAddCommGroup X] {R : ℕ}
    {C : ℝ} (h : BallDistortionLE (k + m) X R C) :
    BallDistortionLE k X R (max C 0 * (3 * (2 * k + 10))) := by
  have hK : (0 : ℝ) < 3 * (2 * k + 10) := by positivity
  obtain ⟨f, s, hs, hf⟩ := h
  refine ⟨fun g => f (latticeInclusion m g), s / (3 * (2 * k + 10)), div_pos hs hK,
    fun g g' hg hg' => ?_⟩
  have hR : ∀ p : lattice k, wordDist 1 p ≤ R → wordDist 1 (latticeInclusion m p) ≤ R := by
    intro p hp
    have := wordDist_latticeInclusion_le m 1 p
    rw [latticeInclusion_one] at this
    exact this.trans hp
  obtain ⟨h1, h2⟩ := hf _ _ (hR g hg) (hR g' hg')
  have e1 : (wordDist (latticeInclusion m g) (latticeInclusion m g') : ℝ) ≤ wordDist g g' := by
    exact_mod_cast wordDist_latticeInclusion_le m g g'
  have e2 := wordDist_le_latticeInclusion hk m g g'
  have hD : (0 : ℝ) ≤ wordDist (latticeInclusion m g) (latticeInclusion m g') := by positivity
  refine ⟨?_, ?_⟩
  · have h3 := mul_le_mul_of_nonneg_left e2 (div_pos hs hK).le
    have e : s / (3 * (2 * k + 10)) *
        (3 * (2 * k + 10) * (wordDist (latticeInclusion m g) (latticeInclusion m g') : ℝ)) =
        s * wordDist (latticeInclusion m g) (latticeInclusion m g') := by
      field_simp
    linarith
  · have h3 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left C 0) hs.le) hD
    have h4 := mul_le_mul_of_nonneg_left e1 (mul_nonneg (le_max_right C 0) hs.le)
    have e : max C 0 * (3 * (2 * k + 10)) * (s / (3 * (2 * k + 10))) * (wordDist g g' : ℝ) =
        max C 0 * s * wordDist g g' := by
      field_simp
    linarith

theorem heisenbergClasses_nested (hk : 1 ≤ k) (X : Type*) [NormedAddCommGroup X] :
    (LatticeEmbeds (k + 1) X → LatticeEmbeds k X) ∧ (GroupEmbeds (k + 1) X → GroupEmbeds k X) ∧
      (BallsEmbedUniformly (k + 1) X → BallsEmbedUniformly k X) :=
  ⟨latticeEmbeds_of_succ hk, groupEmbeds_of_succ hk, ballsEmbedUniformly_of_succ hk⟩

end

end B0197
