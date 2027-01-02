module

public import B0189.MagicSquare.Effects

@[expose] public section

noncomputable section

namespace B0209

open B0189 B0189.Statements B0189.MagicSquare

variable {A : Type} [CStarAlgebra A]

theorem norm_le_one_of_mul_self {Y S : A} (hY : IsSelfAdjoint Y) (hS : IsStarProjection S)
    (h : Y * Y = S) : ‖Y‖ ≤ 1 := by
  have h1 : ‖Y‖ * ‖Y‖ ≤ 1 := by
    rw [← CStarRing.norm_star_mul_self, hY.star_eq, h]
    exact IsStarProjection.norm_le S hS
  nlinarith [norm_nonneg Y]

theorem abs_re_trace_mul_le (τ : TracialState A) {X E : A} (hX : ‖X‖ ≤ 1) (hE : Positive E) :
    |(τ.toLinearMap (X * E)).re| ≤ (τ.toLinearMap E).re :=
  (Complex.abs_re_le_norm _).trans (trace_bound_positive τ X E hX hE)

theorem positive_one_sub {S : A} (hS : IsStarProjection S) : Positive (1 - S) :=
  positive_projection hS.one_sub

theorem positive_one_sub_sub {C R : A} (hC : IsStarProjection C) (hR : Positive R)
    (hn : ‖R‖ ≤ 1) (h₁ : R * C = 0) (h₂ : C * R = 0) : Positive (1 - C - R) := by
  have hCC : C * C = C := hC.isIdempotentElem.eq
  have he : 1 - C - R = star (1 - C) * (1 - R) * (1 - C) := by
    rw [star_sub, star_one, hC.isSelfAdjoint.star_eq]
    simp only [mul_sub, sub_mul, one_mul, mul_one, hCC, h₁, h₂, sub_zero]
    abel
  rw [he]
  exact conj_mem_hermitianSquares (hR.complement hn) (1 - C)

theorem trace_inequality_core (τ : TracialState A)
    {S₁ S₂ C₀ C₁ C₂ V₀ V₁ V₂ Y₀ Y₁ Z₀ Z₁ R₀ R₁ : A}
    (hS₁ : IsStarProjection S₁) (hS₂ : IsStarProjection S₂) (hC₀ : IsStarProjection C₀)
    (hC₁ : IsStarProjection C₁) (hC₂ : IsStarProjection C₂)
    (hsV₀ : IsSelfAdjoint V₀) (hsV₁ : IsSelfAdjoint V₁) (hsV₂ : IsSelfAdjoint V₂)
    (hV₀ : V₀ * V₀ = C₀) (hV₁ : V₁ * V₁ = C₁) (hV₂ : V₂ * V₂ = C₂)
    (hCV₂ : C₂ * V₂ = V₂) (hVC₂ : V₂ * C₂ = V₂)
    (hsY₀ : IsSelfAdjoint Y₀) (hsY₁ : IsSelfAdjoint Y₁) (hY₀ : Y₀ * Y₀ = S₁)
    (hY₁ : Y₁ * Y₁ = S₁) (hYS : Y₀ * S₁ = Y₀)
    (hsZ₀ : IsSelfAdjoint Z₀) (hsZ₁ : IsSelfAdjoint Z₁) (hZ₀ : Z₀ * Z₀ = S₂)
    (hZ₁ : Z₁ * Z₁ = S₂) (hZS : Z₀ * S₂ = Z₀)
    (hYC₀ : C₀ * Y₀ = V₀ * S₁) (hYC₁ : Y₁ * C₁ = S₁ * V₁) (hYC₂ : Y₀ * Y₁ * C₂ = S₁ * V₂)
    (hZC₀ : C₀ * Z₀ = V₀ * S₂) (hZC₁ : Z₁ * C₁ = S₂ * V₁) (hZC₂ : Z₀ * Z₁ * C₂ = -(S₂ * V₂))
    (hR₀ : Positive R₀) (hR₁ : Positive R₁) (hn₀ : ‖R₀‖ ≤ 1) (hn₁ : ‖R₁‖ ≤ 1)
    (h₁₀ : R₁ * C₀ = 0) (h₀₁ : C₀ * R₁ = 0) (h₂₁ : C₂ * R₁ = 0)
    (h₀₁' : R₀ * C₁ = 0) (h₁₀' : C₁ * R₀ = 0) (h₀₂ : R₀ * C₂ = 0) :
    (τ.toLinearMap C₀).re + (τ.toLinearMap C₁).re + (τ.toLinearMap C₂).re +
      (τ.toLinearMap R₀).re + (τ.toLinearMap R₁).re + (τ.toLinearMap S₁).re +
      (τ.toLinearMap S₂).re ≤ 4 := by
  set t : A → ℝ := fun x => (τ.toLinearMap x).re
  have tadd : ∀ x y, t (x + y) = t x + t y := fun x y => by
    show (τ.toLinearMap (x + y)).re = (τ.toLinearMap x).re + (τ.toLinearMap y).re
    rw [map_add, Complex.add_re]
  have tsub : ∀ x y, t (x - y) = t x - t y := fun x y => by
    show (τ.toLinearMap (x - y)).re = (τ.toLinearMap x).re - (τ.toLinearMap y).re
    rw [map_sub, Complex.sub_re]
  have tneg : ∀ x, t (-x) = - t x := fun x => by
    show (τ.toLinearMap (-x)).re = -(τ.toLinearMap x).re
    rw [map_neg, Complex.neg_re]
  have tone : t 1 = 1 := by
    show (τ.toLinearMap 1).re = 1
    rw [τ.map_one, Complex.one_re]
  have trot : ∀ x y, t (x * y) = t (y * x) := fun x y => by
    show (τ.toLinearMap (x * y)).re = (τ.toLinearMap (y * x)).re
    rw [τ.map_mul_comm]
  have hbound : ∀ X E, ‖X‖ ≤ 1 → Positive E → |t (X * E)| ≤ t E :=
    fun X E hX hE => abs_re_trace_mul_le τ hX hE
  have nV₀ := norm_le_one_of_mul_self hsV₀ hC₀ hV₀
  have nV₁ := norm_le_one_of_mul_self hsV₁ hC₁ hV₁
  have nV₂ := norm_le_one_of_mul_self hsV₂ hC₂ hV₂
  have nY₀ := norm_le_one_of_mul_self hsY₀ hS₁ hY₀
  have nY₁ := norm_le_one_of_mul_self hsY₁ hS₁ hY₁
  have nZ₀ := norm_le_one_of_mul_self hsZ₀ hS₂ hZ₀
  have nZ₁ := norm_le_one_of_mul_self hsZ₁ hS₂ hZ₁
  have nC₂ := IsStarProjection.norm_le C₂ hC₂
  have pE₀ := positive_one_sub_sub hC₀ hR₁ hn₁ h₁₀ h₀₁
  have pE₁ := positive_one_sub_sub hC₁ hR₀ hn₀ h₀₁' h₁₀'
  have pS₁ := positive_one_sub hS₁
  have pS₂ := positive_one_sub hS₂
  have rC₀Y : ∀ X, C₀ * (Y₀ * X) = V₀ * (S₁ * X) := fun X => by
    rw [← mul_assoc, hYC₀, mul_assoc]
  have rC₀Z : ∀ X, C₀ * (Z₀ * X) = V₀ * (S₂ * X) := fun X => by
    rw [← mul_assoc, hZC₀, mul_assoc]
  have rYC₁ : ∀ X, Y₁ * (C₁ * X) = S₁ * (V₁ * X) := fun X => by
    rw [← mul_assoc, hYC₁, mul_assoc]
  have rZC₁ : ∀ X, Z₁ * (C₁ * X) = S₂ * (V₁ * X) := fun X => by
    rw [← mul_assoc, hZC₁, mul_assoc]
  have rYS : ∀ X, Y₀ * (S₁ * X) = Y₀ * X := fun X => by rw [← mul_assoc, hYS]
  have rZS : ∀ X, Z₀ * (S₂ * X) = Z₀ * X := fun X => by rw [← mul_assoc, hZS]
  have rCR : ∀ X, C₂ * (R₁ * X) = 0 := fun X => by rw [← mul_assoc, h₂₁, zero_mul]
  have rRV : R₀ * V₂ = 0 := by rw [← hCV₂, ← mul_assoc, h₀₂, zero_mul]
  have kY : C₂ * (Y₀ * Y₁ * V₂) = C₂ * (V₀ * S₁ * V₁ * V₂) +
      C₂ * ((1 - C₀ - R₁) * Y₀ * V₁ * V₂) + C₂ * (Y₀ * Y₁ * (1 - C₁ - R₀) * V₂) := by
    simp only [mul_sub, sub_mul, one_mul, mul_assoc, rC₀Y, rYC₁, rYS, rCR, rRV, mul_zero, sub_zero]
    abel
  have kZ : C₂ * (Z₀ * Z₁ * V₂) = C₂ * (V₀ * S₂ * V₁ * V₂) +
      C₂ * ((1 - C₀ - R₁) * Z₀ * V₁ * V₂) + C₂ * (Z₀ * Z₁ * (1 - C₁ - R₀) * V₂) := by
    simp only [mul_sub, sub_mul, one_mul, mul_assoc, rC₀Z, rZC₁, rZS, rCR, rRV, mul_zero, sub_zero]
    abel
  have tC : ∀ X, t (C₂ * (X * V₂)) = t (X * V₂) := fun X => by
    rw [trot C₂ (X * V₂), mul_assoc, hVC₂]
  have eY := congrArg t kY
  have eZ := congrArg t kZ
  rw [tadd, tadd, tC, tC, tC, tC] at eY eZ
  have sY : Y₀ * Y₁ * V₂ = S₁ * C₂ := by
    rw [← hCV₂, ← mul_assoc, hYC₂, mul_assoc, hV₂]
  have sZ : Z₀ * Z₁ * V₂ = -(S₂ * C₂) := by
    rw [← hCV₂, ← mul_assoc, hZC₂, neg_mul, mul_assoc, hV₂]
  have lY : t (S₁ * C₂) = t C₂ - t (C₂ * (1 - S₁)) := by
    rw [trot C₂ (1 - S₁), sub_mul, one_mul, tsub, sub_sub_cancel]
  have lZ : t (S₂ * C₂) = t C₂ - t (C₂ * (1 - S₂)) := by
    rw [trot C₂ (1 - S₂), sub_mul, one_mul, tsub, sub_sub_cancel]
  have nX : ‖V₁ * V₂ * V₀‖ ≤ 1 := contraction_mul (contraction_mul nV₁ nV₂) nV₀
  have mY : t (V₀ * S₁ * V₁ * V₂) = t (V₁ * V₂ * V₀) - t (V₁ * V₂ * V₀ * (1 - S₁)) := by
    have h1 : V₀ * S₁ * V₁ * V₂ = (V₀ * S₁) * (V₁ * V₂) := by simp only [mul_assoc]
    have h2 : (V₁ * V₂) * (V₀ * S₁) = V₁ * V₂ * V₀ * S₁ := by simp only [mul_assoc]
    rw [h1, trot (V₀ * S₁) (V₁ * V₂), h2, mul_sub, mul_one, tsub, sub_sub_cancel]
  have mZ : t (V₀ * S₂ * V₁ * V₂) = t (V₁ * V₂ * V₀) - t (V₁ * V₂ * V₀ * (1 - S₂)) := by
    have h1 : V₀ * S₂ * V₁ * V₂ = (V₀ * S₂) * (V₁ * V₂) := by simp only [mul_assoc]
    have h2 : (V₁ * V₂) * (V₀ * S₂) = V₁ * V₂ * V₀ * S₂ := by simp only [mul_assoc]
    rw [h1, trot (V₀ * S₂) (V₁ * V₂), h2, mul_sub, mul_one, tsub, sub_sub_cancel]
  have bmY := hbound _ (1 - S₁) nX pS₁
  have bmZ := hbound _ (1 - S₂) nX pS₂
  have bY := hbound C₂ (1 - S₁) nC₂ pS₁
  have bZ := hbound C₂ (1 - S₂) nC₂ pS₂
  have e1 : t ((1 - C₀ - R₁) * Y₀ * V₁ * V₂) = t (Y₀ * V₁ * V₂ * (1 - C₀ - R₁)) := by
    have h : (1 - C₀ - R₁) * Y₀ * V₁ * V₂ = (1 - C₀ - R₁) * (Y₀ * V₁ * V₂) := by
      simp only [mul_assoc]
    rw [h, trot (1 - C₀ - R₁) (Y₀ * V₁ * V₂)]
  have e2 : t (Y₀ * Y₁ * (1 - C₁ - R₀) * V₂) = t (V₂ * Y₀ * Y₁ * (1 - C₁ - R₀)) := by
    rw [trot (Y₀ * Y₁ * (1 - C₁ - R₀)) V₂]
    simp only [mul_assoc]
  have e3 : t ((1 - C₀ - R₁) * Z₀ * V₁ * V₂) = t (Z₀ * V₁ * V₂ * (1 - C₀ - R₁)) := by
    have h : (1 - C₀ - R₁) * Z₀ * V₁ * V₂ = (1 - C₀ - R₁) * (Z₀ * V₁ * V₂) := by
      simp only [mul_assoc]
    rw [h, trot (1 - C₀ - R₁) (Z₀ * V₁ * V₂)]
  have e4 : t (Z₀ * Z₁ * (1 - C₁ - R₀) * V₂) = t (V₂ * Z₀ * Z₁ * (1 - C₁ - R₀)) := by
    rw [trot (Z₀ * Z₁ * (1 - C₁ - R₀)) V₂]
    simp only [mul_assoc]
  have be1 := hbound _ _ (contraction_mul (contraction_mul nY₀ nV₁) nV₂) pE₀
  have be2 := hbound _ _ (contraction_mul (contraction_mul nV₂ nY₀) nY₁) pE₁
  have be3 := hbound _ _ (contraction_mul (contraction_mul nZ₀ nV₁) nV₂) pE₀
  have be4 := hbound _ _ (contraction_mul (contraction_mul nV₂ nZ₀) nZ₁) pE₁
  rw [sY, e1, e2, mY] at eY
  rw [sZ, tneg, e3, e4, mZ] at eZ
  have q₀ : t (1 - C₀ - R₁) = 1 - t C₀ - t R₁ := by rw [tsub, tsub, tone]
  have q₁ : t (1 - C₁ - R₀) = 1 - t C₁ - t R₀ := by rw [tsub, tsub, tone]
  have q₂ : t (1 - S₁) = 1 - t S₁ := by rw [tsub, tone]
  have q₃ : t (1 - S₂) = 1 - t S₂ := by rw [tsub, tone]
  rw [q₀] at be1 be3
  rw [q₁] at be2 be4
  rw [q₂] at bY bmY
  rw [q₃] at bZ bmZ
  obtain ⟨a1, a1'⟩ := abs_le.mp be1
  obtain ⟨a2, a2'⟩ := abs_le.mp be2
  obtain ⟨a3, a3'⟩ := abs_le.mp be3
  obtain ⟨a4, a4'⟩ := abs_le.mp be4
  obtain ⟨a5, a5'⟩ := abs_le.mp bY
  obtain ⟨a6, a6'⟩ := abs_le.mp bZ
  obtain ⟨a7, a7'⟩ := abs_le.mp bmY
  obtain ⟨a8, a8'⟩ := abs_le.mp bmZ
  show t C₀ + t C₁ + t C₂ + t R₀ + t R₁ + t S₁ + t S₂ ≤ 4
  linarith

end B0209
