module

public import B0191.Hyperlinear.ResolventOrder
public import B0191.Hyperlinear.ResolventUpdate

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

variable {d : ℕ} {X : ComplexMatrix d}

theorem cfc_posSemidef_of_nonneg (hx : X.PosSemidef) {g : ℝ → ℝ}
    (hg : ∀ t, 0 ≤ t → 0 ≤ g t) : (cfc g X).PosSemidef := by
  let f (t : ℝ) := Real.sqrt (g t)
  have he : cfc g X = star (cfc f X) * cfc f X := by
    have hh : star (cfc f X) = cfc f X := cfc_predicate f X
    rw [hh, ← cfc_mul f f X (X.finite_real_spectrum.continuousOn _)
      (X.finite_real_spectrum.continuousOn _), Spectral.cfc_eq_conj hx.1,
      Spectral.cfc_eq_conj hx.1]
    have h (i : Fin d) : f (hx.1.eigenvalues i) * f (hx.1.eigenvalues i) =
        g (hx.1.eigenvalues i) := Real.mul_self_sqrt (hg _ (hx.eigenvalues_nonneg i))
    simp only [h]
  rw [he]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem spectralCut_le (hx : X.PosSemidef) {s γ : ℝ} (hs : γ ≤ s) :
    (X - γ • spectralCut s X).PosSemidef := by
  let g := (Set.Ici s).indicator (1 : ℝ → ℝ)
  have he : X - γ • spectralCut s X = cfc (fun t => t - γ * g t) X := by
    have h : cfc (fun t => γ * g t) X = γ • cfc g X := by
      rw [Spectral.cfc_eq_conj hx.1, Spectral.cfc_eq_conj hx.1,
        ← smul_mul_assoc, ← mul_smul_comm]
      congr 2
      ext i j
      by_cases hij : i = j
      · simp [hij, Complex.real_smul]
      simp [hij]
    rw [cfc_sub (fun t : ℝ => t) (fun t => γ * g t) X
      (X.finite_real_spectrum.continuousOn _) (X.finite_real_spectrum.continuousOn _),
      cfc_id' ℝ X hx.1.isSelfAdjoint, h]
    rfl
  rw [he]
  apply cfc_posSemidef_of_nonneg hx
  intro t ht
  unfold g
  rw [Spectral.indicator_Ici_apply]
  split_ifs with h
  · rw [mul_one]
    exact sub_nonneg.mpr (hs.trans h)
  simpa using ht

theorem normalizedTrace_mul_projection {p : ComplexMatrix d} (hp : star p = p)
    (hp' : p * p = p) (Y : ComplexMatrix d) :
    normalizedTrace (star Y * Y * p) = ‖matrixVector (Y * p)‖ ^ 2 := by
  rw [← normalizedTrace_star_mul, star_mul, hp, mul_assoc p,
    normalizedTrace_mul_comm p, mul_assoc _ (Y * p) p, mul_assoc Y p p, hp', mul_assoc]

theorem spectralCut_mul_bound (hx : X.PosSemidef) {s γ : ℝ} (hs : γ ≤ s)
    (Y : ComplexMatrix d) :
    γ * ‖matrixVector (Y * spectralCut s X)‖ ^ 2 ≤ normalizedTrace (star Y * Y * X) := by
  have hp := Spectral.cut_projection X s
  have h := normalizedTrace_mul_mono (spectralCut_le hx hs)
    (Matrix.posSemidef_conjTranspose_mul_self Y)
  rw [← Matrix.star_eq_conjTranspose, mul_smul_comm, normalizedTrace_smul,
    normalizedTrace_mul_projection (p := spectralCut s X) hp.1 hp.2] at h
  exact h

theorem spectralCut_resolvent_drop {A f : ComplexMatrix d} (ha : A.PosSemidef)
    (hf : star f = f) (hf' : f * f = f) {c s γ : ℝ} (hc : 0 < c) (hs : γ ≤ s) :
    let D := resolvent (c • A) - resolvent (c • A + c • f)
    c * γ * ‖matrixVector (A * spectralCut s D)‖ ^ 2 ≤ ‖matrixVector f‖ ^ 2 := by
  have hb := ha.smul hc.le
  have hh := resolvent_antitone hb ((projection_posSemidef hf hf').smul hc.le)
  have ht := (spectralCut_mul_bound hh hs (c • A)).trans
    (normalizedTrace_resolvent_drop hb hf hf' hc.le)
  rw [smul_mul_assoc, matrixVector_real_smul, abs_of_pos hc] at ht
  dsimp only
  apply le_of_mul_le_mul_left _ hc
  linarith only [ht]

end

end B0191
