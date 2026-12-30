module

public import B0191.Hyperlinear.SpectralOrder

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

variable {d : ℕ} {R A : ComplexMatrix d}

theorem spectral_complement_bound (hr : R.PosSemidef) (s : ℝ) :
    (s • (1 - spectralCut s R) - (R - R * spectralCut s R)).PosSemidef := by
  let g := (Set.Ici s).indicator (1 : ℝ → ℝ)
  let f (t : ℝ) := s - t
  let b (t : ℝ) := 1 - g t
  have he : cfc f R = s • (1 : ComplexMatrix d) - R := by
    unfold f
    rw [cfc_sub (fun _ => s) (fun t => t) R, cfc_id' ℝ R hr.1.isSelfAdjoint,
      cfc_const s R hr.1.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]
  have hb : cfc b R = 1 - spectralCut s R := by
    unfold b
    rw [cfc_sub (fun _ => (1 : ℝ)) g R (R.finite_real_spectrum.continuousOn _)
      (R.finite_real_spectrum.continuousOn _), cfc_const (1 : ℝ) R hr.1.isSelfAdjoint, map_one]
    rfl
  have h : (cfc (fun t => f t * b t) R).PosSemidef := by
    apply cfc_posSemidef_of_nonneg hr
    intro t _
    unfold f b g
    rw [Spectral.indicator_Ici_apply]
    split_ifs with h
    · simp
    simpa using sub_nonneg.mpr (le_of_not_ge h)
  rwa [cfc_mul f b R (R.finite_real_spectrum.continuousOn _)
    (R.finite_real_spectrum.continuousOn _), he, hb, sub_mul, smul_mul_assoc, one_mul,
    mul_sub R, mul_one] at h

theorem normalizedTrace_high_cut {T : ComplexMatrix d} (hr : R.PosSemidef)
    (hr' : (1 - R).PosSemidef) (ht : T.PosSemidef) (ht' : (1 - T).PosSemidef) :
    normalizedTrace T ≤ ‖matrixVector (upperSpectralProjection R)‖ ^ 2 +
      64 * normalizedTrace (T * (1 - R)) := by
  let Q := upperSpectralProjection R
  have hq : star Q = Q ∧ Q * Q = Q := Spectral.cut_projection _ _
  have hp := projection_posSemidef hq.1 hq.2
  have hc : Q * R = R * Q := by
    have hh : star (R * Q) = R * Q := by
      unfold Q upperSpectralProjection
      rw [mul_cfc_eq hr.1]
      exact cfc_predicate (fun t : ℝ => t * (Set.Ici (63 / 64)).indicator 1 t) R
    rwa [star_mul, hq.1, show star R = R from hr.1] at hh
  have hu : (Q - R * Q).PosSemidef := by
    have h := hr'.conjTranspose_mul_mul_same Q
    rwa [← Matrix.star_eq_conjTranspose, hq.1, mul_sub, mul_one, sub_mul, hq.2, hc,
      mul_assoc, hq.2] at h
  have h₁ := normalizedTrace_mul_mono (spectral_complement_bound hr (63 / 64)) ht
  change normalizedTrace (T * (R - R * Q)) ≤
    normalizedTrace (T * ((63 / 64 : ℝ) • (1 - Q))) at h₁
  rw [mul_smul_comm, normalizedTrace_smul, mul_sub, mul_sub, mul_one, normalizedTrace_sub,
    normalizedTrace_sub] at h₁
  have h₂ := normalizedTrace_mul_mono hu ht
  have h₃ := normalizedTrace_mul_nonneg ht' hp
  rw [sub_mul, one_mul, normalizedTrace_sub] at h₃
  change _ ≤ ‖matrixVector Q‖ ^ 2 + _
  rw [← normalizedTrace_star_mul, hq.1, hq.2, mul_sub, mul_one, normalizedTrace_sub]
  linarith only [h₁, h₂, h₃]

theorem normalizedTrace_scaled_resolvent (ha : A.PosSemidef) (hd : 0 < d)
    {c : ℝ} (hc : 0 < c) :
    normalizedTrace (resolvent (c • A)) ≤
      ‖matrixVector (upperSpectralProjection (resolvent A))‖ ^ 2 + 64 / c := by
  let R := resolvent A
  let T := resolvent (c • A)
  have hb := ha.smul hc.le
  have hr := (resolvent_posDef ha).posSemidef
  have ht := (resolvent_posDef hb).posSemidef
  refine (normalizedTrace_high_cut hr (one_sub_resolvent ha) ht
    (one_sub_resolvent hb)).trans (add_le_add_right ?_ _)
  have hh : c • (T * (1 - R)) = R - T * R := by
    have h := mul_resolvent ha
    rw [add_mul, one_mul] at h
    have h' := resolvent_mul hb
    rw [mul_add, mul_one] at h'
    rw [← show A * R = 1 - R from eq_sub_of_add_eq' h, ← mul_smul_comm, ← smul_mul_assoc,
      ← mul_assoc, show T * (c • A) = 1 - T from eq_sub_of_add_eq' h', sub_mul, one_mul]
  have h := congrArg normalizedTrace hh
  rw [normalizedTrace_smul, normalizedTrace_sub] at h
  have hu := normalizedTrace_nonneg (one_sub_resolvent ha)
  rw [normalizedTrace_sub, normalizedTrace_one hd] at hu
  rw [le_div_iff₀ hc]
  linarith only [h, hu, normalizedTrace_mul_nonneg ht hr]

end

end B0191
