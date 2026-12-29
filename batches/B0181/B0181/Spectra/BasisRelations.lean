module

public import B0181.Flock.Perturbation
public import B0181.Spectra.Exchange
public import B0181.Spectra.LinearSystems
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.RingTheory.Noetherian.Basic

@[expose] public section

open B0178

namespace B0181

variable {α : Type} [DecidableEq α] {m : ℕ}

def relationSpectrum (s : BasisRelations α) : Set ℕ :=
  {p | p.Prime ∧ ∃ (L : Type) (_ : Field L) (_ : Finite L) (_ : CharP L p)
    (σ : L ≃+* L) (μ : Finset α → ℤ) (c : Finset α → α → α → L),
      μ ∈ relationModule s ∧ (∀ B i j, c B i j ≠ 0) ∧
        ∀ T ∈ s.2, SatisfiesExchangeEquations T μ σ c}

theorem finite_exchangeEquations [Finite α] (e : (Finset α × α × α) ≃ Fin m)
    (U : Set (Set (Finset α))) : (exchangeEquations e U).Finite := by
  let f := fun t : Set (Finset α) × Finset α × Finset α × α × α =>
    exchangeEquation e t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2
  apply (Set.finite_range f).subset
  rintro _ ⟨T, -, B, -, C, -, i, -, j, rfl⟩
  exact ⟨(T, B, C, i, j), rfl⟩

theorem exchangePowers_sum (e : (Finset α × α × α) ≃ Fin m) {k : ℕ}
    (ρ : Fin k → Finset α → ℤ) (z : Fin k → ℤ) (j : Fin m) :
    exchangePowers e (∑ i, z i • ρ i) j = ∑ i, z i * exchangePowers e (ρ i) j := by
  simp only [exchangePowers, exchangeDifference, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    mul_sub, Finset.sum_sub_distrib]

theorem relationSpectrum_eq (s : BasisRelations α)
    (e : (Finset α × α × α) ≃ Fin m) {k : ℕ} (ρ : Fin k → Finset α → ℤ)
    (hρ : Submodule.span ℤ (Set.range ρ) = relationModule s) :
    relationSpectrum s = linearPowerSpectrum (fun j i => exchangePowers e (ρ i) j)
      (exchangeEquations e s.2) (Set.range (DifferencePolynomial.var (m := m) (k := m))) := by
  ext p
  constructor
  · rintro ⟨hp, L, _, _, _, σ, μ, c, hμ, hc, h⟩
    rw [← hρ, Submodule.mem_span_range_iff_exists_fun] at hμ
    obtain ⟨z, rfl⟩ := hμ
    let x := fun i => c (e.symm i).1 (e.symm i).2.1 (e.symm i).2.2
    have hx : exchangeValues e x = c := by
      funext B i j
      simp [exchangeValues, x]
    refine ⟨hp, L, inferInstance, inferInstance, inferInstance, σ, z, x, ?_, ?_⟩
    · simp only [← exchangePowers_sum]
      rwa [eval_exchangeEquations, hx]
    · rintro _ ⟨i, rfl⟩
      exact hc _ _ _
  · rintro ⟨hp, L, _, _, _, σ, z, x, he, hd⟩
    refine ⟨hp, L, inferInstance, inferInstance, inferInstance, σ, ∑ i, z i • ρ i,
      exchangeValues e x, ?_, fun B i j => hd _ ⟨e (B, i, j), rfl⟩, ?_⟩
    · rw [← hρ, Submodule.mem_span_range_iff_exists_fun]
      exact ⟨z, rfl⟩
    · rw [← eval_exchangeEquations]
      simp only [exchangePowers_sum]
      exact he

theorem isExistentialSpectrum_relationSpectrum [Fintype α] (s : BasisRelations α) :
    IsExistentialSpectrum (relationSpectrum s) := by
  obtain ⟨k, ρ, hρ⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (IsNoetherian.noetherian (relationModule s))
  let e := Fintype.equivFin (Finset α × α × α)
  rw [relationSpectrum_eq s e ρ hρ]
  exact isExistentialSpectrum_linearPowerSpectrum _ (finite_exchangeEquations e _)
    (Set.finite_range _)

end B0181
