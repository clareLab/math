module

public import B0189.MagicSquare.Effects

@[expose] public section

noncomputable section

namespace B0189.MagicSquare

variable {A ι : Type} [CStarAlgebra A] [DecidableEq ι] {e : ℝ} {s t : Finset ι}

theorem projection_sum_error (P : ι → A) (hp : ∀ i, IsStarProjection (P i))
    (he : 0 ≤ e) (hs : s.card ≤ 240) (ht : t.card ≤ 240)
    (h : ∀ i ∈ s, ∀ j ∈ t, i ≠ j → ‖P i * P j‖ ≤ e) :
    ‖(∑ i ∈ s, P i) * (∑ j ∈ t, P j) - ∑ i ∈ s ∩ t, P i‖ ≤ 57600 * e := by
  have hi : ∑ i ∈ s ∩ t, P i = ∑ i ∈ s, ∑ j ∈ t, if i = j then P i else 0 := by
    have hu : s ∩ t = s.filter (· ∈ t) := by ext; simp
    rw [hu, Finset.sum_filter]
    simp
  rw [hi, Finset.sum_mul, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ _i ∈ s, ∑ _j ∈ t, e := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i his => ?_)
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hjt => ?_)
      by_cases hij : i = j
      · subst j
        simpa [(hp i).isIdempotentElem.eq] using he
      · simpa [hij] using h i his j hjt hij
    _ = s.card * ((t.card : ℝ) * e) := by simp
    _ ≤ 240 * (240 * e) := by gcongr <;> exact_mod_cast ‹_›
    _ = _ := by ring

def factor (e : ℝ) := (1 + 57600 * e)⁻¹

theorem factor_pos (he : 0 ≤ e) : 0 < factor e := by unfold factor; positivity

theorem factor_le (he : 0 ≤ e) : factor e ≤ 1 :=
  inv_le_one_of_one_le₀ (by linarith)

theorem factor_bound (he : 0 ≤ e) : 1 - factor e ≤ 57600 * e := by
  have h : factor e * (1 + 57600 * e) = 1 := inv_mul_cancel₀ (by positivity)
  nlinarith [factor_le he]

def scaled (e : ℝ) (x : A) := (factor e : ℂ) • x

theorem scaled_norm (he : 0 ≤ e) (x : A) : ‖scaled e x‖ = factor e * ‖x‖ := by
  rw [scaled, norm_smul, Complex.norm_real, Real.norm_of_nonneg (factor_pos he).le]

theorem scaled_contraction {x : A} (he : 0 ≤ e) (hx : Positive x)
    (h : ‖x * x - x‖ ≤ 57600 * e) : ‖scaled e x‖ ≤ 1 := by
  have hn := norm_sub_norm_le (x * x) x
  have hq : ‖x * x‖ = ‖x‖ * ‖x‖ := by
    calc
      _ = ‖star x * x‖ := by rw [hx.selfAdjoint]
      _ = _ := CStarRing.norm_star_mul_self
  rw [hq] at hn
  rw [scaled_norm he, factor, inv_mul_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (‖x‖ - 1)]

theorem scaled_error {x y z : A} (he : 0 ≤ e) (hz : ‖scaled e z‖ ≤ 1)
    (h : ‖x * y - z‖ ≤ 57600 * e) :
    ‖scaled e x * scaled e y - scaled e z‖ ≤ 2 * (57600 * e) := by
  have hu : scaled e x * scaled e y - scaled e z =
      scaled e (scaled e (x * y - z)) - ((1 - factor e : ℝ) : ℂ) • scaled e z := by
    simp only [scaled, smul_mul_assoc, mul_smul_comm, smul_sub, Complex.ofReal_sub,
      Complex.ofReal_one, sub_smul, one_smul]
    abel
  have hb (u : A) : ‖scaled e u‖ ≤ ‖u‖ := by
    rw [scaled_norm he]
    exact mul_le_of_le_one_left (norm_nonneg _) (factor_le he)
  rw [hu, two_mul]
  apply (norm_sub_le _ _).trans
  refine add_le_add ((hb _).trans ((hb _).trans h)) ?_
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (factor_le he))]
  exact (mul_le_of_le_one_right (sub_nonneg.mpr (factor_le he)) hz).trans (factor_bound he)

end B0189.MagicSquare

end
