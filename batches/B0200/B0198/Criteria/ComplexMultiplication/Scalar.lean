module

public import B0198.Criteria.Arithmetic.AbsoluteFrobenius
public import B0198.Criteria.Arithmetic.PrimeNorms
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

noncomputable section

namespace B0198.Criteria

open B0198.Arithmetic B0198.Twists NumberField Polynomial

theorem charpoly_smul_one {M : Type} [AddCommGroup M] [Module ℚ_[2] M] [Module.Free ℚ_[2] M]
    [Module.Finite ℚ_[2] M] (c : ℚ_[2]) :
    (c • (1 : Module.End ℚ_[2] M)).charpoly = (X - C c) ^ Module.finrank ℚ_[2] M := by
  have h := LinearMap.charpoly_sub_smul (c • (1 : Module.End ℚ_[2] M)) c
  rw [sub_self, LinearMap.charpoly_zero] at h
  have e : (X + C c).comp (X - C c) = (X : ℚ_[2][X]) := by simp
  calc (c • (1 : Module.End ℚ_[2] M)).charpoly
      = ((c • (1 : Module.End ℚ_[2] M)).charpoly.comp (X + C c)).comp (X - C c) := by
        rw [Polynomial.comp_assoc, e, Polynomial.comp_X]
    _ = (X - C c) ^ Module.finrank ℚ_[2] M := by rw [← h, Polynomial.X_pow_comp]

theorem isSquare_of_quadratic_roots (f : ℤ[X]) (c : ℚ_[2]) (N : ℕ)
    (hf : (X - C c) ^ 2 = f.map (Int.castRingHom ℚ_[2]))
    (hroots : ∀ z ∈ (f.map (Int.castRingHom ℂ)).roots, ‖z‖ = Real.sqrt N) : IsSquare N := by
  have hq : (X - C c) ^ 2 = X ^ 2 + C (-2 * c) * X + C (c ^ 2) := by
    simp only [map_mul, map_neg, map_pow, map_ofNat]
    ring
  have hc1 : ((f.coeff 1 : ℤ) : ℚ_[2]) = -2 * c := by
    have := congrArg (fun g => g.coeff 1) hf
    simp only [hq, coeff_map, eq_intCast] at this
    rw [← this]
    simp only [coeff_add, coeff_X_pow, coeff_C_mul_X, coeff_C]
    norm_num
  have hc0 : ((f.coeff 0 : ℤ) : ℚ_[2]) = c ^ 2 := by
    have := congrArg (fun g => g.coeff 0) hf
    simp only [hq, coeff_map, eq_intCast] at this
    rw [← this]
    simp only [coeff_add, coeff_X_pow, coeff_C_mul_X, coeff_C]
    norm_num
  have hrel : f.coeff 1 ^ 2 = 4 * f.coeff 0 := by
    have : ((f.coeff 1 ^ 2 - 4 * f.coeff 0 : ℤ) : ℚ_[2]) = 0 := by
      push_cast
      rw [hc1, hc0]
      ring
    have := (Int.cast_eq_zero (α := ℚ_[2])).1 this
    linarith
  have hc1' : Int.castRingHom ℚ_[2] (f.coeff 1) = -2 * c := by
    rw [eq_intCast]
    exact hc1
  have hc0' : Int.castRingHom ℚ_[2] (f.coeff 0) = c ^ 2 := by
    rw [eq_intCast]
    exact hc0
  have hfeq : f = X ^ 2 + C (f.coeff 1) * X + C (f.coeff 0) := by
    apply Polynomial.map_injective (Int.castRingHom ℚ_[2]) (RingHom.injective_int _)
    rw [← hf, hq]
    simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_X,
      Polynomial.map_C, hc1', hc0']
  set r : ℂ := -((f.coeff 1 : ℤ) : ℂ) / 2
  have hr2 : ((f.coeff 0 : ℤ) : ℂ) = r ^ 2 := by
    have : ((f.coeff 1 ^ 2 : ℤ) : ℂ) = ((4 * f.coeff 0 : ℤ) : ℂ) := by rw [hrel]
    push_cast at this
    simp only [r]
    linear_combination (-1 / 4 : ℂ) * this
  have h1 : Int.castRingHom ℂ (f.coeff 1) = -2 * r := by
    rw [eq_intCast]
    simp only [r]
    ring
  have h0 : Int.castRingHom ℂ (f.coeff 0) = r ^ 2 := by
    rw [eq_intCast]
    exact hr2
  have hmapC : f.map (Int.castRingHom ℂ) = (X - C r) ^ 2 := by
    conv_lhs => rw [hfeq]
    simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_X,
      Polynomial.map_C, h1, h0]
    simp only [map_mul, map_neg, map_pow, map_ofNat]
    ring
  have hroot : r ∈ (f.map (Int.castRingHom ℂ)).roots := by
    rw [hmapC, mem_roots (pow_ne_zero 2 (X_sub_C_ne_zero r))]
    simp
  have hnorm := hroots r hroot
  have hN : (f.coeff 1 : ℝ) ^ 2 = 4 * N := by
    have h1 : ‖r‖ = |(f.coeff 1 : ℝ)| / 2 := by
      simp only [r, norm_div, norm_neg, Complex.norm_intCast]
      norm_num
    rw [h1] at hnorm
    have h2 := congrArg (· ^ 2) hnorm
    simp only [div_pow, sq_abs, Real.sq_sqrt (Nat.cast_nonneg N)] at h2
    linarith
  have hZ : f.coeff 1 ^ 2 = 4 * (N : ℤ) := by exact_mod_cast hN
  obtain ⟨b, hb⟩ : Even (f.coeff 1) := by
    rcases Int.even_or_odd (f.coeff 1) with h | h
    · exact h
    · exfalso
      have h3 : Odd (f.coeff 1 ^ 2) := h.pow
      rw [hZ] at h3
      exact Int.not_even_iff_odd.2 h3 ⟨2 * N, by ring⟩
  have hb2 : b ^ 2 = (N : ℤ) := by
    have : 4 * (b ^ 2 - N) = 0 := by
      rw [hb] at hZ
      linear_combination hZ
    linarith
  refine ⟨b.natAbs, ?_⟩
  have : ((b.natAbs * b.natAbs : ℕ) : ℤ) = N := by
    rw [Int.natAbs_mul_self, ← sq, hb2]
  exact_mod_cast this.symm

variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]

theorem isSquare_of_scalar_frobenius (A : AbelianRealization F L) (hd : A.dimension = 1)
    (hW : WeilBound A) {p : PrimeIdeal F} (hp : p ∉ A.badPrimes) {P : Ideal (𝓞 L)}
    (hP : P.IsPrime) (hl : P.LiesOver p.asIdeal) {φ : Gal(L/F)} (hφ : IsFrobenius L p P φ)
    {c : ℚ_[2]} (hc : A.rep φ = c • 1) : IsSquare (Nat.card (𝓞 F ⧸ p.asIdeal)) := by
  obtain ⟨f, hf, hroots⟩ := hW p hp P hP hl φ hφ
  have hfin : Module.finrank ℚ_[2] (Space (2 * A.dimension)) = 2 := by
    rw [Module.finrank_fin_fun, hd]
  rw [hc, charpoly_smul_one, hfin] at hf
  rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
  exact isSquare_of_quadratic_roots f c _ hf hroots

theorem exists_nonscalar (A : AbelianRealization F L) (hd : A.dimension = 1)
    (hW : WeilBound A) : ∃ g : Gal(L/F), ∀ c : ℚ_[2], A.rep g ≠ c • 1 := by
  obtain ⟨p, hp, hns⟩ := exists_prime_not_isSquare A.badPrimes
  obtain ⟨P, hP, hl⟩ := exists_prime_liesOver (L := L) p
  obtain ⟨φ, hφ⟩ := exists_isFrobenius p P hP hl
  exact ⟨φ, fun c hc => hns (isSquare_of_scalar_frobenius A hd hW hp hP hl hφ hc)⟩

end B0198.Criteria
