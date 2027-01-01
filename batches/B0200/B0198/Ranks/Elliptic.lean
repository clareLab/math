module

public import B0198.Realizations.RankLaws
public import B0198.Corollaries
public import Mathlib.Algebra.Polynomial.AlgebraMap

@[expose] public section

noncomputable section

namespace B0198.Twists

open B0198.Arithmetic NumberField Polynomial

variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
  {𝒜 : RealizationClass}

theorem rank_twist_eq {A : AbelianRealization F L} {E : WeierstrassCurve F} (hR : Realizes A E)
    (a : SquareClass F) : rank (quadraticTwist E a) = Module.finrank ℚ (A.Points a) :=
  (Classical.choice (hR.2.1 a)).finrank_eq.symm

theorem square_of_quadratic {D : Type} [Ring D] (u : D) (t n : ℤ)
    (hu : u * u = (t : D) * u - n) :
    (2 * u - (t : D)) * (2 * u - (t : D)) = ((t ^ 2 - 4 * n : ℤ) : D) := by
  have hp : aeval u (X ^ 2 - C t * X + C n) = 0 := by
    simp only [map_add, map_sub, map_mul, map_pow, aeval_X, eq_intCast, map_intCast]
    rw [sq, hu]
    abel
  have hpoly : (2 * X - C t) * (2 * X - C t) =
      4 * (X ^ 2 - C t * X + C n) + (C t ^ 2 - 4 * C n) := by ring
  have h := congrArg (aeval u) hpoly
  rw [map_add, map_mul _ 4, hp] at h
  simp only [map_mul, map_sub, map_pow, aeval_X, eq_intCast, map_intCast, map_ofNat] at h
  rw [h]
  push_cast
  simp

theorem rosati_ne_of_complexMultiplication (hE : RealizationHypotheses 𝒜)
    {A : AbelianRealization F L} (hA : A ∈ 𝒜 F L) (E : WeierstrassCurve F) [E.IsElliptic]
    (hR : Realizes A E) {t n : ℤ} (hcm : HasComplexMultiplication E t n) :
    ∃ u : A.Endomorphisms, A.rosati u ≠ u := by
  obtain ⟨u, hu⟩ := (hE.ellipticEndomorphisms F L E A hA hR).2 t n hcm
  have hfd := finiteDimensional_endomorphisms A (hE.rosatiPositive F L A hA)
  have hvv := square_of_quadratic u t n hu
  have hk : t ^ 2 - 4 * n < 0 := by linarith [hcm.1]
  have hcast : ∀ k : ℤ, (k : A.Endomorphisms) = algebraMap ℚ A.Endomorphisms (k : ℚ) := fun k =>
    (map_intCast _ k).symm
  refine ⟨2 * u - (t : A.Endomorphisms), fun hrv => ?_⟩
  have hv0 : 2 * u - (t : A.Endomorphisms) ≠ 0 := by
    intro h0
    rw [h0, zero_mul, hcast] at hvv
    have : ((t ^ 2 - 4 * n : ℤ) : ℚ) = 0 :=
      (algebraMap ℚ A.Endomorphisms).injective (by rw [← hvv, map_zero])
    have : t ^ 2 - 4 * n = 0 := by exact_mod_cast this
    omega
  have hpos := hE.rosatiPositive F L A hA _ hv0
  rw [hrv, hvv] at hpos
  have hm : LinearMap.mulLeft ℚ ((t ^ 2 - 4 * n : ℤ) : A.Endomorphisms) =
      ((t ^ 2 - 4 * n : ℤ) : Module.End ℚ A.Endomorphisms) := LinearMap.ext fun x => by
    rw [LinearMap.mulLeft_apply, intCast_apply_eq_smul, zsmul_eq_mul]
  rw [hm, ← zsmul_one, map_zsmul, LinearMap.trace_one, zsmul_eq_mul] at hpos
  have hk' : ((t ^ 2 - 4 * n : ℤ) : ℚ) < 0 := by exact_mod_cast hk
  have := mul_nonpos_of_nonpos_of_nonneg hk'.le
    (Nat.cast_nonneg (α := ℚ) (Module.finrank ℚ A.Endomorphisms))
  linarith

theorem vanishes_rank_of_complexMultiplication (hG : Statements.GeneratingClasses)
    (hE : SemisimpleRealizationHypotheses 𝒜) (E : WeierstrassCurve F) [E.IsElliptic]
    (hcm : ComplexMultiplication E) :
    Vanishes Set.univ fun a => rank (quadraticTwist E a) := by
  obtain ⟨A, hA, hR⟩ := hE.weierstrass F (AlgebraicClosure F) E
  obtain ⟨t, n, h⟩ := hcm
  obtain ⟨u, hu⟩ := rosati_ne_of_complexMultiplication hE.toRealizationHypotheses hA E hR h
  have := vanishes_points_of_rosati A hG hE.toSemisimpleAbelianHypotheses hA hu
  simpa only [rank_twist_eq hR] using this

theorem vanishes_rank_sub_one (hG : Statements.GeneratingClasses)
    (hE : SemisimpleRealizationHypotheses 𝒜)
    (E : WeierstrassCurve F) [E.IsElliptic] :
    Vanishes Set.univ fun a => rank (quadraticTwist E a) - 1 := by
  obtain ⟨A, hA, hR⟩ := hE.weierstrass F (AlgebraicClosure F) E
  rcases (hE.ellipticEndomorphisms F _ E A hA hR).1 with ⟨hD, -⟩ | ⟨-, -, hcm⟩
  · have := vanishes_rankOver A hG hE.toSemisimpleAbelianHypotheses hA
    simpa only [rankOver_eq A hD, ← rank_twist_eq hR] using this
  · exact vanishes_of_le (fun a => Nat.sub_le _ _)
      (vanishes_rank_of_complexMultiplication hG hE E hcm)

theorem complexMultiplicationRanks (hG : Statements.GeneratingClasses) :
    ComplexMultiplicationRanks := by
  intro 𝒜 w hE F _ _ E _ U hcm hU
  have h := vanishes_of_density hU
    (vanishes_rank_of_complexMultiplication hG hE.toSemisimpleRealizationHypotheses E hcm)
  exact ⟨tendsto_mass_zero_of_vanishes hU h, h⟩

end B0198.Twists
