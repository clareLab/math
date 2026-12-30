module

public import B0191.Hyperlinear.SpectralCorners

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

variable {d : ℕ} {X Y A B e : ComplexMatrix d} {s b : ℝ}

theorem normalizedTrace_mul_upper (hx : (b • (1 : ComplexMatrix d) - X).PosSemidef)
    (hy : Y.PosSemidef) :
    normalizedTrace (X * Y) ≤ b * normalizedTrace Y := by
  have hh := normalizedTrace_mul_nonneg hx hy
  rwa [sub_mul, smul_mul_assoc, one_mul, normalizedTrace_sub, normalizedTrace_smul,
    sub_nonneg] at hh

theorem spectral_remainder (ha : A.PosSemidef) (hs : 0 < s) :
    let Q := spectralCut s A
    (A - A * Q).PosSemidef ∧ normalizedTrace (A - A * Q) ≤ s * ((A.rank : ℝ) / d) := by
  let g (t : ℝ) := t * (Set.Ici s).indicator 1 t
  have he : A * spectralCut s A = cfc g A := mul_cfc_eq ha.1 _
  dsimp only
  rw [he, normalizedTrace_sub]
  constructor
  · have hh : A - cfc g A = cfc (fun t => t - g t) A := by
      rw [cfc_sub (fun t : ℝ => t) g A (A.finite_real_spectrum.continuousOn _)
        (A.finite_real_spectrum.continuousOn _), cfc_id' ℝ A ha.1.isSelfAdjoint]
    rw [hh]
    apply cfc_posSemidef_of_nonneg ha
    intro t ht
    exact sub_nonneg.mpr (mul_le_of_le_one_right ht (Spectral.indicator_Ici_le_one _ _))
  · apply normalizedTrace_cfc_loss ha (by simp [g])
    intro t _
    unfold g
    rw [Spectral.indicator_Ici_apply]
    split_ifs with h
    · simpa using hs.le
    simpa using le_of_not_ge h

theorem spectralCut_mul_le (ha : A.PosSemidef) (ha' : (1 - A).PosSemidef) (s : ℝ) :
    let Q := spectralCut s A
    (Q - A * Q).PosSemidef := by
  let Q := spectralCut s A
  have hq : star Q = Q ∧ Q * Q = Q := Spectral.cut_projection _ _
  have hh : star (A * Q) = A * Q := by
    unfold Q spectralCut
    rw [mul_cfc_eq ha.1]
    exact cfc_predicate (fun t : ℝ => t * (Set.Ici s).indicator 1 t) A
  rw [star_mul, hq.1, show star A = A from ha.1] at hh
  have h := ha'.conjTranspose_mul_mul_same Q
  rw [← Matrix.star_eq_conjTranspose, hq.1, mul_sub, mul_one, sub_mul, hq.2, hh,
    mul_assoc, hq.2] at h
  exact h

theorem projection_sub_posSemidef (ha : star A = A) (ha' : A * A = A)
    (he : star e = e) (he' : e * e = e) (hae : A * e = e) : (A - e).PosSemidef := by
  have hea : e * A = e := Spectral.mul_eq_self_of_mul_eq_self ha he hae
  apply projection_posSemidef
  · rw [star_sub, ha, he]
  rw [sub_mul, mul_sub, mul_sub, ha', hae, hea, he', sub_self, sub_zero]

theorem normalizedTrace_spectralCut_loss (ha : A.PosSemidef) (ha' : (1 - A).PosSemidef)
    (hs : 0 < s) (hx : X.PosSemidef) (hx' : (b • (1 : ComplexMatrix d) - X).PosSemidef)
    (he : star e = e) (he' : e * e = e) (hqe : spectralCut s A * e = e) :
    normalizedTrace (X * A) ≤ normalizedTrace (X * e) +
      b * (normalizedTrace (spectralCut s A) - normalizedTrace e) +
      b * (s * ((A.rank : ℝ) / d)) := by
  have hq : star (spectralCut s A) = spectralCut s A ∧
      spectralCut s A * spectralCut s A = spectralCut s A := Spectral.cut_projection _ _
  have h₁ := normalizedTrace_mul_upper hx' (projection_sub_posSemidef hq.1 hq.2 he he' hqe)
  have h₂ := normalizedTrace_mul_mono (spectralCut_mul_le ha ha' s) hx
  have h₃ := normalizedTrace_mul_upper hx' (spectral_remainder ha hs).1
  have h₄ := (spectral_remainder ha hs).2
  rw [mul_sub, normalizedTrace_sub, normalizedTrace_sub] at h₁
  rw [mul_sub, normalizedTrace_sub] at h₃
  have hb : 0 ≤ b * (s * ((A.rank : ℝ) / d) - normalizedTrace (A - A * spectralCut s A)) := by
    by_cases hd : d = 0
    · simp [hd, normalizedTrace]
    have hn := normalizedTrace_nonneg (hx'.add hx)
    rw [sub_add_cancel, normalizedTrace_smul, normalizedTrace_one (Nat.pos_of_ne_zero hd),
      mul_one] at hn
    exact mul_nonneg hn (sub_nonneg.mpr h₄)
  linarith only [h₁, h₂, h₃, hb]

end

end B0191
