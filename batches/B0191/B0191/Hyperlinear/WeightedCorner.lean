module

public import B0191.Hyperlinear.SquareRootEnergy

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

variable {G : Type} {d : ℕ} {D e : ComplexMatrix d} {s : ℝ}

def weightedCorner (e D : ComplexMatrix d) : ComplexMatrix d := e * cfc Real.sqrt D

theorem weightedCorner_range (he : e * e = e) (D : ComplexMatrix d) :
    e * weightedCorner e D = weightedCorner e D := by
  rw [weightedCorner, ← mul_assoc, he]

theorem weightedCorner_complement (he : star e = e) (he' : e * e = e)
    (hd : D.PosSemidef) :
    D - star (weightedCorner e D) * weightedCorner e D =
      star (weightedCorner e D - cfc Real.sqrt D) *
        (weightedCorner e D - cfc Real.sqrt D) := by
  let R := cfc Real.sqrt D
  have hr : star R = R := cfc_predicate Real.sqrt D
  have hh : R * R = D := square_root_mul_self hd
  change D - star (e * R) * (e * R) = star (e * R - R) * (e * R - R)
  rw [star_sub, star_mul, he, hr, sub_mul, mul_sub, mul_sub, hh, mul_assoc R e R,
    mul_assoc R e (e * R), ← mul_assoc e e, he']
  abel

theorem weightedCorner_trace (he : star e = e) (he' : e * e = e) (hd : D.PosSemidef) :
    normalizedTrace (star (weightedCorner e D) * weightedCorner e D) =
      normalizedTrace (e * D) := by
  have hh : star (cfc Real.sqrt D) = cfc Real.sqrt D := cfc_predicate Real.sqrt D
  rw [weightedCorner, star_mul, he, hh, mul_assoc, ← mul_assoc e e, he',
    normalizedTrace_mul_comm, mul_assoc, square_root_mul_self hd]

theorem weightedCorner_loss (he : star e = e) (he' : e * e = e) (hd : D.PosSemidef)
    (hd' : (1 - D).PosSemidef) (hs : 0 < s) (hqe : spectralCut s D * e = e) :
    ‖matrixVector (weightedCorner e D - cfc Real.sqrt D)‖ ^ 2 ≤
      normalizedTrace (spectralCut s D) - normalizedTrace e + s * ((D.rank : ℝ) / d) := by
  have hp := projection_posSemidef he he'
  have hp' := projection_sub_posSemidef (star_one _) (one_mul _) he he' (one_mul _)
  have he₁ : ((1 : ℝ) • (1 : ComplexMatrix d) - (1 - e)).PosSemidef := by
    rw [one_smul, sub_sub_cancel]
    exact hp
  have h := normalizedTrace_spectralCut_loss hd hd' hs hp' he₁ he he' hqe
  rw [sub_mul, one_mul, normalizedTrace_sub, sub_mul, one_mul, he', sub_self, one_mul,
    one_mul, show normalizedTrace (0 : ComplexMatrix d) = 0 by simp [normalizedTrace],
    zero_add] at h
  rw [← normalizedTrace_star_mul, ← weightedCorner_complement he he' hd, normalizedTrace_sub,
    weightedCorner_trace he he' hd]
  exact h

theorem weightedCorner_energy (S : Finset G) (U : G → UnitaryMatrix d)
    (he : star e = e) (he' : e * e = e) (hd : D.PosSemidef)
    (hd' : (1 - D).PosSemidef) (hs : 0 < s) (hqe : spectralCut s D * e = e) :
    commutatorEnergy S U (weightedCorner e D) ≤
      commutatorEnergy S U D / s + 3 * s * ((D.rank : ℝ) / d) +
        2 * (normalizedTrace (spectralCut s D) - normalizedTrace e) := by
  have h := square_root_energy S U hd hs.le
  have hh : 2 * commutatorEnergy S U (cfc Real.sqrt D) ≤
      commutatorEnergy S U D / s + s * ((D.rank : ℝ) / d) := by
    apply le_of_mul_le_mul_left _ hs
    rw [mul_add, mul_div_cancel₀ _ hs.ne']
    linarith only [h]
  linarith only [hh, weightedCorner_loss he he' hd hd' hs hqe,
    energy_sub_le S U (cfc Real.sqrt D) (weightedCorner e D)]

end

end B0191
