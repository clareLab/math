module

public import B0191.Hyperlinear.ResolventMinimum

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

variable {d : ℕ} {A B : ComplexMatrix d}

theorem resolvent_sub_mul (ha : A.PosSemidef) (hb : B.PosSemidef) :
    (resolvent A - resolvent B) * (1 + B) = resolvent A * (B - A) := by
  rw [sub_mul, resolvent_mul hb, mul_sub, resolvent_mul_self ha, mul_add, mul_one]
  abel

theorem resolvent_remainder (ha : A.PosSemidef) (hb : B.PosSemidef) :
    let X := resolvent A * (B - A)
    (resolvent A - resolvent B) * (1 + B) * star (resolvent A - resolvent B) =
      X * resolvent B * star X := by
  let X := resolvent A * (B - A)
  have he : X * resolvent B = resolvent A - resolvent B := by
    unfold X
    rw [← resolvent_sub_mul ha hb, mul_assoc, mul_resolvent hb, mul_one]
  have hr : star (resolvent B) = resolvent B := (resolvent_posDef hb).isHermitian
  dsimp only
  rw [resolvent_sub_mul ha hb, ← he, star_mul, hr, ← mul_assoc _ (resolvent B)]

theorem normalizedTrace_resolvent_variation (ha : A.PosSemidef) (hb : B.PosSemidef) :
    let X := resolvent A * (B - A)
    normalizedTrace (1 - resolvent A) +
        normalizedTrace (X * star (resolvent A)) - normalizedTrace (X * star X) ≤
      normalizedTrace (1 - resolvent B) := by
  let X := resolvent A * (B - A)
  have hh := congrArg normalizedTrace (resolvent_variation ha hb)
  rw [resolvent_remainder ha hb, normalizedTrace_add, normalizedTrace_add] at hh
  have ht := normalizedTrace_nonneg
    ((one_sub_resolvent hb).mul_mul_conjTranspose_same X)
  rw [← Matrix.star_eq_conjTranspose, mul_sub, mul_one, sub_mul, normalizedTrace_sub] at ht
  change _ + normalizedTrace (X * star (resolvent A)) - normalizedTrace (X * star X) ≤ _
  rw [← hh]
  exact sub_le_iff_le_add.mpr (add_le_add_right (sub_nonneg.mp ht) _)

def resolventFunctional (A : ComplexMatrix d) : ℝ :=
  normalizedTrace A + normalizedTrace (1 - resolvent A)

def resolventDifferential (A Y : ComplexMatrix d) : ℝ :=
  normalizedTrace Y + normalizedTrace (resolvent A * Y * star (resolvent A))

theorem resolventFunctional_lower (ha : A.PosSemidef) {Y : ComplexMatrix d} {s : ℝ}
    (hb : (A + s • Y).PosSemidef) :
    resolventFunctional A + s * resolventDifferential A Y -
        s ^ 2 * normalizedTrace (resolvent A * Y * star (resolvent A * Y)) ≤
      resolventFunctional (A + s • Y) := by
  have ht := normalizedTrace_resolvent_variation ha hb
  dsimp only at ht
  simp only [add_sub_cancel_left, mul_smul_comm, star_smul, star_trivial s,
    smul_mul_assoc, normalizedTrace_smul] at ht
  rw [resolventFunctional, resolventFunctional, normalizedTrace_add, normalizedTrace_smul,
    resolventDifferential]
  linarith only [ht]

theorem resolventDifferential_nonpos (ha : A.PosSemidef) {Y : ComplexMatrix d}
    (h : ∀ s : ℝ, 0 < s → s ≤ 1 → (A + s • Y).PosSemidef ∧
      resolventFunctional (A + s • Y) ≤ resolventFunctional A) :
    resolventDifferential A Y ≤ 0 := by
  by_contra! hpos
  let x := resolventDifferential A Y
  let z := normalizedTrace (resolvent A * Y * star (resolvent A * Y))
  have hx : 0 < x := hpos
  have hz : 0 ≤ z := normalizedTrace_nonneg
    (Matrix.posSemidef_self_mul_conjTranspose (resolvent A * Y))
  let s := x / (x + z)
  have hs : 0 < s := by unfold s; positivity
  have hs' : s ≤ 1 := (div_le_one (by positivity)).mpr (by linarith only [hz])
  have he : s * (x + z) = x := div_mul_cancel₀ _ (by positivity)
  have ht := (resolventFunctional_lower ha (h s hs hs').1).trans (h s hs hs').2
  have hu : s * z < x := by linarith only [he, mul_pos hs hx]
  change resolventFunctional A + s * x - s ^ 2 * z ≤ resolventFunctional A at ht
  linarith only [ht, mul_lt_mul_of_pos_left hu hs]

end

end B0191
