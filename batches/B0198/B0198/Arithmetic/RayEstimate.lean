module

public import B0198.Arithmetic.LatticeEstimate

public section

namespace B0198.Arithmetic

open MeasureTheory Bornology NumberField mixedEmbedding Units.dirichletUnitTheorem Module
open scoped Classical

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
variable {K : Type*} [Field K] [NumberField K]
variable {B : logSpace K → ℝ} {W : ℝ → F} {z : F} {p : ℕ} {C : ℝ}

theorem SignedEstimate.ray (h : SignedEstimate B W z p C) {m J : IntegralIdeal K}
    (hj : IsCoprime J.val m.val) {Y R A : ℝ} (hr : 0 < R) (hy : R ^ finrank ℚ K = Y)
    (hR : residueRadius m ≤ R) (ha : 0 < A) (h0 : W 0 = 0) (hw : ∀ x, A < x → W x = 0) :
    ‖(∑ I ∈ rayIdealSublevel m J (A * Y), W (idealNorm I / Y)) -
      (rayMass m B * Y) • z‖ ≤ rayMass m B * Y * (C * (residueRadius m / R) ^ p) := by
  obtain ⟨hb, hi, hp, hs⟩ := h
  have hY : 0 < Y := hy ▸ pow_pos hr _
  apply rayMean hj hY ha W hb hi hp h0 hw (fun s => (hs s).1)
  intro L t s x
  have hu : ∏ w, rayScale L Y t w ^ InfinitePlace.mult w =
      (idealNorm L * R ^ finrank ℚ K)⁻¹ := by rw [hy, rayScale_product L hY t]
  have he := (hs s).2 (dilatedLattice (m * L) _ (rayScale_pos L t hY))
    (residueRadius m / R) (div_pos (residueRadius_pos _) hr) ((div_le_one hr).mpr hR)
    (scaledCoveringRadius m L _ _ hr hu) x
  rw [scaledCovolume m L _ _ hu, hy] at he
  exact he

omit [CompleteSpace F] in
theorem SignedEstimate.mono (h : SignedEstimate B W z p C) {D : ℝ} (hd : C ≤ D) :
    SignedEstimate B W z p D := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun s => ⟨(h.2.2.2 s).1, ?_⟩⟩
  intro L _ _ ρ hp hr hc a
  exact ((h.2.2.2 s).2 L ρ hp hr hc a).trans
    (mul_le_mul_of_nonneg_right hd (pow_nonneg hp.le p))

end B0198.Arithmetic
