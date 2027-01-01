module

public import B0207.Block.Space

@[expose] public section

namespace B0207

noncomputable section

open MeasureTheory Set
open scoped RealInnerProductSpace

theorem norm_sub_le_of_horizontal {E : Type*} [NormedAddCommGroup E] (Φ : ℝ × ℝ × ℝ → E)
    {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ x i t, ‖Φ (heisenbergMul x (horizontalStep i t)) - Φ x‖ ≤ L * |t|)
    (x y : ℝ × ℝ × ℝ) : ‖Φ y - Φ x‖ ≤ L * heisenbergDist x y := by
  have hpath : ∀ (p : List (Fin 2 × ℝ)) x,
      ‖Φ (heisenbergMul x (pathProduct p)) - Φ x‖ ≤ L * pathLength p := by
    intro p
    induction p with
    | nil => simp
    | cons s p ih =>
      intro x
      rw [pathProduct_cons, ← heisenbergMul_assoc, pathLength_cons]
      calc _ ≤ ‖Φ (heisenbergMul (heisenbergMul x (horizontalStep s.1 s.2)) (pathProduct p)) -
              Φ (heisenbergMul x (horizontalStep s.1 s.2))‖ +
            ‖Φ (heisenbergMul x (horizontalStep s.1 s.2)) - Φ x‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ L * pathLength p + L * |s.2| := add_le_add (ih _) (h x s.1 s.2)
        _ = L * (|s.2| + pathLength p) := by ring
  have hall : ∀ ℓ ∈ horizontalPathLengths (heisenbergMul (heisenbergInv x) y),
      ‖Φ y - Φ x‖ ≤ L * ℓ := by
    rintro _ ⟨p, hp, rfl⟩
    have h := hpath p x
    rwa [hp, heisenbergMul_inv_cancel_left] at h
  rcases hL.eq_or_lt with h0 | hpos
  · obtain ⟨ℓ, hℓ⟩ := horizontalPathLengths_nonempty (heisenbergMul (heisenbergInv x) y)
    have := hall ℓ hℓ
    rw [← h0, zero_mul] at this ⊢
    exact this
  rw [← div_le_iff₀' hpos]
  unfold heisenbergDist heisenbergNorm
  refine le_csInf (horizontalPathLengths_nonempty _) fun ℓ hℓ => ?_
  rw [div_le_iff₀' hpos]
  exact hall ℓ hℓ

def horizontalEnergy (φ : ℝ × ℝ × ℝ → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin 2, ∫ w, horizontalDerivative i φ w ^ 2)

theorem horizontalEnergy_nonneg (φ : ℝ × ℝ × ℝ → ℝ) : 0 ≤ horizontalEnergy φ :=
  Real.sqrt_nonneg _

theorem norm_toLTwo_horizontalDerivative_le {r : ℝ} (hr : 0 < r) (x : ℝ × ℝ × ℝ) (i : Fin 2)
    {φ : ℝ × ℝ × ℝ → ℝ} (hφ : IsTestFunction φ) :
    ‖toLTwo (scaledTranslate r x (horizontalDerivative i φ))‖ ≤ horizontalEnergy φ := by
  have hsq := norm_toLTwo_scaledTranslate_sq hr x
    (memLp_scaledTranslate hr.ne' x (hφ.horizontalDerivative i))
  refine Real.le_sqrt_of_sq_le ?_
  rw [hsq]
  have hle : ∫ w, horizontalDerivative i φ w ^ 2 ≤
      ∑ j : Fin 2, ∫ w, horizontalDerivative j φ w ^ 2 :=
    Finset.single_le_sum (f := fun j => ∫ w, horizontalDerivative j φ w ^ 2)
      (fun _ _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ i)
  simpa only [sq] using hle

theorem norm_toLTwo_scaledTranslate_sub_le {r : ℝ} (hr : 0 < r) {φ : ℝ × ℝ × ℝ → ℝ}
    (hφ : IsTestFunction φ) (x y : ℝ × ℝ × ℝ) :
    ‖toLTwo (scaledTranslate r y φ) - toLTwo (scaledTranslate r x φ)‖ ≤
      horizontalEnergy φ / r * heisenbergDist x y := by
  refine norm_sub_le_of_horizontal (fun z => toLTwo (scaledTranslate r z φ))
    (div_nonneg (horizontalEnergy_nonneg φ) hr.le) (fun x i t => ?_) x y
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (x := 0) (y := t)
    (f := fun t => r⁻¹ • (r • toLTwo (scaledTranslate r (heisenbergMul x
      (horizontalStep i t)) φ)))
    (fun s _ => ((hasDerivAt_toLTwo_scaledTranslate hr x i hφ s).const_smul r⁻¹
      ).hasDerivWithinAt)
    (fun s _ => by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (norm_toLTwo_horizontalDerivative_le hr _ i hφ)
        hr.le)
    convex_univ (mem_univ _) (mem_univ _)
  simpa [smul_smul, inv_mul_cancel₀ hr.ne'] using h

end

end B0207
