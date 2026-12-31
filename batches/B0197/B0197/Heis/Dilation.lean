module

public import B0197.Heis.Metric

@[expose] public section

namespace B0197

open Statements

noncomputable section

variable {k : ℕ}

def dilation (r : ℝ) (g : Heis k) : Heis k :=
  ⟨r • g.x, r • g.y, r ^ 2 * g.t⟩

theorem dilation_mul (r : ℝ) (g h : Heis k) :
    dilation r (g * h) = dilation r g * dilation r h := by
  ext i
  · simp [dilation, Heis.mul_x]
  · simp [dilation, Heis.mul_y]
  · simp only [dilation, Heis.mul_t, symp_smul]
    ring

theorem dilation_one (r : ℝ) : dilation r (1 : Heis k) = 1 := by
  ext i <;> simp [dilation, Heis.one_x, Heis.one_y, Heis.one_t]

theorem dilation_inv (r : ℝ) (g : Heis k) : dilation r g⁻¹ = (dilation r g)⁻¹ := by
  ext i <;> simp [dilation, Heis.inv_x, Heis.inv_y, Heis.inv_t]

theorem dilation_dilation (r s : ℝ) (g : Heis k) :
    dilation r (dilation s g) = dilation (r * s) g := by
  ext i
  · simp [dilation, mul_assoc]
  · simp [dilation, mul_assoc]
  · simp only [dilation]
    ring

theorem dilation_one_left (g : Heis k) : dilation 1 g = g := by
  ext i <;> simp [dilation]

theorem dilation_horiz (r : ℝ) (p : (Fin k → ℝ) × (Fin k → ℝ)) :
    dilation r (horiz p) = horiz (r • p) := by
  ext i <;> simp [dilation, horiz]

theorem dilation_pathProd (r : ℝ) (l : List ((Fin k → ℝ) × (Fin k → ℝ))) :
    dilation r (pathProd l) = pathProd (l.map (r • ·)) := by
  induction l with
  | nil => simp [pathProd_nil, dilation_one]
  | cons p l ih => rw [List.map_cons, pathProd_cons, pathProd_cons, dilation_mul, ih,
      dilation_horiz]

theorem pathLength_smul (r : ℝ) (l : List ((Fin k → ℝ) × (Fin k → ℝ))) :
    pathLength (l.map (r • ·)) = |r| * pathLength l := by
  induction l with
  | nil => simp [pathLength_nil]
  | cons p l ih => rw [List.map_cons, pathLength_cons, pathLength_cons, ih, horizNorm_smul,
      mul_add]

theorem heisDist_dilation_le (hk : 0 < k) {r : ℝ} (hr : 0 < r) (g h : Heis k) :
    heisDist (dilation r g) (dilation r h) ≤ r * heisDist g h := by
  have : heisDist (dilation r g) (dilation r h) / r ≤ heisDist g h := by
    refine le_heisDist (pathLengths_nonempty hk g h) fun l hl => ?_
    rw [div_le_iff₀ hr]
    have := heisDist_le_pathLength (g := dilation r g) (h := dilation r h) (l.map (r • ·))
      (by rw [← dilation_pathProd, ← dilation_mul, hl])
    rw [pathLength_smul, abs_of_pos hr] at this
    linarith
  rw [div_le_iff₀ hr] at this
  linarith

theorem heisDist_dilation (hk : 0 < k) {r : ℝ} (hr : 0 < r) (g h : Heis k) :
    heisDist (dilation r g) (dilation r h) = r * heisDist g h := by
  refine le_antisymm (heisDist_dilation_le hk hr g h) ?_
  have := heisDist_dilation_le hk (inv_pos.2 hr) (dilation r g) (dilation r h)
  rw [dilation_dilation, dilation_dilation, inv_mul_cancel₀ hr.ne', dilation_one_left,
    dilation_one_left] at this
  have h2 := mul_le_mul_of_nonneg_left this hr.le
  rwa [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul] at h2

end

end B0197
