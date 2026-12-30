module

public import B0192.Sylvester.Variation

@[expose] public section

namespace B0192

universe u

open Matrix

variable {R : Type u} [Ring R] {U : DivRep R}
  {ι κ μ σ : Type*} [Fintype ι] [Fintype κ] [Fintype μ] [DecidableEq μ] [Fintype σ]

theorem mul_eq_zero_of_variation (hu : U.IsUniversal) (hR : IsSylvesterDomain R)
    (E : Subfield U.D) (A : Matrix ι κ R)
    (B : Matrix ι μ U.D) (C : Matrix μ κ U.D)
    (Y : Matrix σ ι U.D) (X : Matrix κ Unit U.D)
    (hy : Y * A.map U.map = 0) (hx : A.map U.map * X = 0)
    (hi : LinearIndependent E (fun j => (C * X) j ()))
    (hv : let g := leftMultiplication U.D
      ∀ w : Module.End ℤ U.D, (∀ a : E, w * g a = g a * w) →
        ∃ (δ : R →+ Module.End ℤ U.D) (P : Matrix ι ι (Module.End ℤ U.D))
          (Q : Matrix κ κ (Module.End ℤ U.D)),
          (∀ a b, δ (a * b) = δ a * g (U.map b) + g (U.map a) * δ b) ∧
          A.map δ = B.map g * diagonal (fun _ => w) * C.map g +
            P * (A.map U.map).map g + (A.map U.map).map g * Q) :
    Y * B = 0 := by
  let g := leftMultiplication U.D
  have he (w : Module.End ℤ U.D) (hw : ∀ a : E, w * g a = g a * w) :
      (Y * B).map g * diagonal (fun _ : μ => w) * (C * X).map g =
        (0 : Matrix σ Unit (Module.End ℤ U.D)) := by
    obtain ⟨δ, P, Q, hd, ha⟩ := hv w hw
    have hm := mul_derivation_mul_eq_zero hu hR g δ hd A Y X hy hx
    have hl : Y.map g * (A.map U.map).map g = 0 := by
      rw [← Matrix.map_mul, hy, Matrix.map_zero _ (map_zero g)]
    have hr : (A.map U.map).map g * X.map g = 0 := by
      rw [← Matrix.map_mul, hx, Matrix.map_zero _ (map_zero g)]
    rw [ha, Matrix.mul_add, Matrix.mul_add, ← Matrix.mul_assoc _ _ Q, hl, Matrix.zero_mul,
      add_zero, Matrix.add_mul, Matrix.mul_assoc _ (P * _), Matrix.mul_assoc P, hr,
      Matrix.mul_zero, Matrix.mul_zero, add_zero] at hm
    rw [Matrix.map_mul, Matrix.map_mul]
    simpa only [g, Matrix.mul_assoc] using hm
  ext i j
  exact eq_zero_of_sum_mul_endomorphism E hi (fun a => (Y * B) i a) (fun w hw => by
    have h := congrArg (fun M => M i ()) (he w hw)
    rw [Matrix.mul_apply] at h
    simpa only [Matrix.mul_diagonal, Matrix.map_apply, Matrix.zero_apply] using h) j

end B0192
