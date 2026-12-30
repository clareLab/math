module

public import B0191.Hyperlinear.CommonThreshold

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

variable {d : ℕ} {A B f : ComplexMatrix d}

theorem normalizedTrace_smul (t : ℝ) (X : ComplexMatrix d) :
    normalizedTrace (t • X) = t * normalizedTrace X := by
  rw [normalizedTrace, normalizedTrace, Matrix.trace_smul, Complex.real_smul,
    Complex.re_ofReal_mul, mul_div_assoc]

theorem normalizedTrace_mul_mono (ha : (B - A).PosSemidef) {X : ComplexMatrix d}
    (hx : X.PosSemidef) :
    normalizedTrace (X * A) ≤ normalizedTrace (X * B) := by
  have ht := normalizedTrace_mul_nonneg hx ha
  rwa [mul_sub, normalizedTrace_sub, sub_nonneg] at ht

theorem resolvent_sub_upper (ha : A.PosSemidef) (hb : B.PosSemidef) :
    let R := resolvent A
    (R * B * R - (R - resolvent (A + B))).PosSemidef := by
  let R := resolvent A
  let T := resolvent (A + B)
  let C := 1 + (A + B)
  have hc : C.PosSemidef := Matrix.PosSemidef.one.add (ha.add hb)
  have hr : star R = R := (resolvent_posDef ha).isHermitian
  have ht : star T = T := (resolvent_posDef (ha.add hb)).isHermitian
  have h₁ : R * C = 1 + R * B := by
    unfold C
    rw [← add_assoc, mul_add, show R * (1 + A) = 1 from resolvent_mul ha]
  have h₂ : T * C = 1 := resolvent_mul (ha.add hb)
  have h₃ : C * T = 1 := mul_resolvent (ha.add hb)
  have h := hc.conjTranspose_mul_mul_same (R - T)
  rw [← Matrix.star_eq_conjTranspose, star_sub, hr, ht, sub_mul R T C, sub_mul,
    mul_sub (R * C), mul_assoc R C T, h₃, mul_one, h₁, h₂, one_mul, add_mul,
    one_mul, add_sub_cancel_left] at h
  exact h

theorem one_sub_resolvent_contraction (ha : A.PosSemidef) :
    Spectral.IsContraction (1 - resolvent A) := by
  have hh : star (resolvent A) = resolvent A := (resolvent_posDef ha).isHermitian
  have ht : (resolvent A - resolvent A * resolvent A).PosSemidef := by
    have h := ha.conjTranspose_mul_mul_same (resolvent A)
    have h' := resolvent_mul ha
    rw [mul_add, mul_one] at h'
    rw [← Matrix.star_eq_conjTranspose, hh, eq_sub_of_add_eq' h', sub_mul, one_mul] at h
    exact h
  have hs : (1 - star (1 - resolvent A) * (1 - resolvent A)).PosSemidef := by
    rw [star_sub, star_one, hh, sub_mul, one_mul, mul_sub, mul_one]
    convert ((resolvent_posDef ha).posSemidef.add ht) using 1
    abel
  intro x
  have hx := (Complex.nonneg_iff.mp (hs.dotProduct_mulVec_nonneg x)).1
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Complex.sub_re] at hx
  rw [Spectral.euclideanSq_mulVec, Spectral.euclideanSq_eq]
  exact sub_nonneg.mp hx

theorem normalizedTrace_resolvent_drop (ha : A.PosSemidef) (hf : star f = f)
    (hf' : f * f = f) {c : ℝ} (hc : 0 ≤ c) :
    let R := resolvent A
    normalizedTrace (star A * A * (R - resolvent (A + c • f))) ≤
      c * ‖matrixVector f‖ ^ 2 := by
  let R := resolvent A
  have h := normalizedTrace_mul_mono
    (resolvent_sub_upper ha ((projection_posSemidef hf hf').smul hc))
    (Matrix.posSemidef_conjTranspose_mul_self A)
  refine h.trans ?_
  have he : star R = R := (resolvent_posDef ha).isHermitian
  have ht : A * R = 1 - R := by
    have hh := mul_resolvent ha
    rw [add_mul, one_mul] at hh
    exact eq_sub_of_add_eq' hh
  have hu : normalizedTrace (star A * A * (R * f * R)) =
      ‖matrixVector (A * R * f)‖ ^ 2 := by
    rw [← normalizedTrace_star_mul, star_mul, star_mul, hf, he,
      mul_assoc f, normalizedTrace_mul_comm f, mul_assoc _ (A * R * f) f,
      mul_assoc (A * R) f f, hf', mul_assoc R (star A),
      normalizedTrace_mul_comm R]
    simp only [mul_assoc]
  rw [← Matrix.star_eq_conjTranspose, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
    normalizedTrace_smul, hu, ht]
  exact mul_le_mul_of_nonneg_left (matrixVector_contraction
    (one_sub_resolvent_contraction ha) _) hc

end

end B0191
