module

public import B0181.Spectra.Frobenius

@[expose] public section

noncomputable section

open B0178

namespace B0181

variable {m k p : ℕ} {K : Type} [Field K]

namespace DifferencePolynomial

open MvPolynomial

def shiftBound (n : Fin k → ℤ) : DifferencePolynomial m k → ℤ
  | var _ => 0
  | const _ => 0
  | add f g => max (shiftBound n f) (shiftBound n g)
  | mul f g => max (shiftBound n f) (shiftBound n g)
  | neg f => shiftBound n f
  | apply j f => shiftBound n f - n j

def shiftedPolynomial (p : ℕ) (n : Fin k → ℤ) (t : ℤ) :
    DifferencePolynomial m k → MvPolynomial (Fin m) ℤ
  | var i => X i ^ (p ^ t.toNat)
  | const a => C a
  | add f g => shiftedPolynomial p n t f + shiftedPolynomial p n t g
  | mul f g => shiftedPolynomial p n t f * shiftedPolynomial p n t g
  | neg f => -shiftedPolynomial p n t f
  | apply j f => shiftedPolynomial p n (t + n j) f

theorem aeval_shiftedPolynomial (σ : K ≃+* K) (hσ : ∀ z, σ z = z ^ p)
    (n : Fin k → ℤ) (x : Fin m → K) (f : DifferencePolynomial m k) (t : ℤ)
    (ht : f.shiftBound n ≤ t) :
    aeval x (f.shiftedPolynomial p n t) =
      (σ ^ t) (f.eval (fun i => σ ^ n i) x) := by
  induction f generalizing t with
  | var i =>
    change 0 ≤ t at ht
    rw [shiftedPolynomial, map_pow, aeval_X, eval]
    have h : (σ ^ (t.toNat : ℤ)) (x i) = x i ^ (p ^ t.toNat) := by
      rw [zpow_natCast, RingAut.coe_pow, show ⇑σ = (· ^ p) from funext hσ, pow_iterate]
    rwa [Int.toNat_of_nonneg ht, eq_comm] at h
  | const a => simp [shiftedPolynomial, eval]
  | add f g ihf ihg =>
    rw [shiftBound, max_le_iff] at ht
    rw [shiftedPolynomial, map_add, ihf t ht.1, ihg t ht.2, eval, map_add]
  | mul f g ihf ihg =>
    rw [shiftBound, max_le_iff] at ht
    rw [shiftedPolynomial, map_mul, ihf t ht.1, ihg t ht.2, eval, map_mul]
  | neg f ih =>
    rw [shiftedPolynomial, map_neg, ih t ht, eval, map_neg]
  | apply j f ih =>
    rw [shiftBound, sub_le_iff_le_add] at ht
    rw [shiftedPolynomial, ih _ ht, zpow_add, RingAut.mul_apply, eval]

def polynomial (p : ℕ) (n : Fin k → ℤ) (f : DifferencePolynomial m k) :
    MvPolynomial (Fin m) ℤ :=
  f.shiftedPolynomial p n (f.shiftBound n)

theorem aeval_polynomial_eq_zero_iff (σ : K ≃+* K) (hσ : ∀ z, σ z = z ^ p)
    (n : Fin k → ℤ) (x : Fin m → K) (f : DifferencePolynomial m k) :
    aeval x (f.polynomial p n) = 0 ↔ f.eval (fun i => σ ^ n i) x = 0 := by
  rw [polynomial, aeval_shiftedPolynomial σ hσ n x f _ le_rfl, map_eq_zero_iff _ (σ ^ _).injective]

end DifferencePolynomial

namespace DifferenceSystem

open DifferencePolynomial

theorem exists_finite_solution_zpow [Fact p.Prime] [CharP K p] (σ : K ≃+* K)
    (hσ : ∀ z, σ z = z ^ p) (e : Set (DifferencePolynomial m k)) (n : Fin k → ℤ)
    (x : Fin m → K) (he : ∀ f ∈ e, f.eval (fun i => σ ^ n i) x = 0) :
    ∃ (L : Type) (_ : Field L) (_ : Finite L) (_ : CharP L p) (y : Fin m → L),
      ∀ f ∈ e, f.eval (fun i => frobeniusEquiv L p ^ n i) y = 0 := by
  let := ZMod.algebra K p
  have hs : IsSolvableIn (polynomial p n '' e) K := by
    refine ⟨x, ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    exact (aeval_polynomial_eq_zero_iff σ hσ n x f).mpr (he f hf)
  obtain ⟨L, _, _, _, y, hy⟩ := exists_finite_solution_of_algebra (k := ZMod p) hs
  have : Finite L := Module.finite_of_finite (ZMod p)
  have : CharP L p := charP_of_injective_algebraMap (algebraMap (ZMod p) L).injective p
  refine ⟨L, inferInstance, inferInstance, inferInstance, y, fun f hf => ?_⟩
  apply (aeval_polynomial_eq_zero_iff (frobeniusEquiv L p) (fun _ => rfl) n y f).mp
  exact hy _ ⟨f, hf, rfl⟩

end DifferenceSystem

end B0181
