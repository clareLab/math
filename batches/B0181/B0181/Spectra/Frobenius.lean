module

public import B0181.Spectra.Equations
public import B0178.Representation.PolynomialSystems
public import Mathlib.Algebra.Ring.Aut
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

noncomputable section

open B0178

namespace B0181

variable {m k p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

theorem exists_pow_frobenius_eq [Finite K] (σ : K ≃+* K) :
    ∃ n : ℕ, ∀ x : K, σ x = x ^ (p ^ n) := by
  let := ZMod.algebra K p
  let τ : K ≃ₐ[ZMod p] K :=
    { σ with
      commutes' := fun c => by
        change σ (algebraMap (ZMod p) K c) = _
        rw [← ZMod.natCast_zmod_val c, map_natCast, map_natCast] }
  obtain ⟨i, hi⟩ :=
    (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow (ZMod p) K).surjective τ
  refine ⟨i.val, fun x => ?_⟩
  change τ x = _
  rw [← hi, AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, ZMod.card]

theorem frobeniusEquiv_pow_apply [Finite K] (n : ℕ) (x : K) :
    (frobeniusEquiv K p ^ n) x = x ^ (p ^ n) := by
  rw [RingAut.coe_pow]
  exact congrFun (pow_iterate p n) x

namespace DifferencePolynomial

open MvPolynomial

def toMvPolynomial (p : ℕ) (n : Fin k → ℕ) :
    DifferencePolynomial m k → MvPolynomial (Fin m) ℤ
  | var i => X i
  | const a => C a
  | add f g => toMvPolynomial p n f + toMvPolynomial p n g
  | mul f g => toMvPolynomial p n f * toMvPolynomial p n g
  | neg f => -toMvPolynomial p n f
  | apply j f => toMvPolynomial p n f ^ (p ^ n j)

omit [Fact p.Prime] [CharP K p] in
theorem aeval_toMvPolynomial (σ : Fin k → K ≃+* K) (n : Fin k → ℕ)
    (hσ : ∀ j x, σ j x = x ^ (p ^ n j)) (x : Fin m → K) (f : DifferencePolynomial m k) :
    aeval x (f.toMvPolynomial p n) = f.eval σ x := by
  induction f <;> simp_all [eval, toMvPolynomial]

end DifferencePolynomial

namespace DifferenceSystem

open DifferencePolynomial

theorem exists_finite_solution_of_equations (p : ℕ) [Fact p.Prime]
    (e : List (DifferencePolynomial m k)) (n : Fin k → ℕ)
    (h : p ∈ polynomialSpectrum (toMvPolynomial p n '' {f | f ∈ e})) :
    ∃ (L : Type) (_ : Field L) (_ : Finite L) (_ : CharP L p) (x : Fin m → L),
      ∀ f ∈ e, f.eval (fun j => frobeniusEquiv L p ^ n j) x = 0 := by
  obtain ⟨F, _, hF, hs⟩ := h
  have : CharP F p := hF ▸ ringChar.charP F
  let := ZMod.algebra F p
  obtain ⟨L, _, _, _, x, hx⟩ := exists_finite_solution_of_algebra (k := ZMod p) hs
  have : Finite L := Module.finite_of_finite (ZMod p)
  have : CharP L p := charP_of_injective_algebraMap (algebraMap (ZMod p) L).injective p
  refine ⟨L, inferInstance, inferInstance, inferInstance, x, fun f hf => ?_⟩
  rw [← aeval_toMvPolynomial _ n (fun j => frobeniusEquiv_pow_apply (p := p) (n j))]
  exact hx _ ⟨f, hf, rfl⟩

theorem mem_spectrum_equations_iff (e : List (DifferencePolynomial m k)) :
    p ∈ (DifferenceSystem.mk m k e []).spectrum ↔
      ∃ n : Fin k → ℕ, p ∈ polynomialSpectrum
        (toMvPolynomial p n '' {f | f ∈ e}) := by
  rw [mem_spectrum_mk]
  constructor
  · rintro ⟨-, L, _, _, _, σ, x, he, -⟩
    choose n hn using fun j => exists_pow_frobenius_eq (p := p) (σ j)
    refine ⟨n, L, inferInstance, ringChar.eq L p, x, ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    rw [aeval_toMvPolynomial σ n hn, he f hf]
  · rintro ⟨n, hn⟩
    obtain ⟨L, _, _, _, x, he⟩ := exists_finite_solution_of_equations p e n hn
    exact ⟨Fact.out, L, inferInstance, inferInstance, inferInstance, _, x, he, by simp⟩

end DifferenceSystem

end B0181
