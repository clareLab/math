module

public import B0182.Range.Criteria
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas

@[expose] public section

namespace B0182

open MeasureTheory Finset
open scoped BigOperators

variable {Γ X Y : Type*} [AddCommGroup Γ] [MeasurableSpace X] [MeasurableSpace Y]
  [AddAction Γ X] [AddAction Γ Y]

theorem measurable_sum_mul_toCircle {n : ℕ} (c : Fin n → ℂ) {P : Fin n → Y → UnitAddCircle}
    (hP : ∀ i, Measurable (P i)) :
    Measurable fun y => ∑ i, c i * (AddCircle.toCircle (P i y) : ℂ) :=
  Finset.measurable_sum _ fun i _ => measurable_const.mul
    ((continuous_subtype_val.comp AddCircle.continuous_toCircle).measurable.comp (hP i))

theorem isPolynomial_comp {μ : Measure X} {ν : Measure Y} {π : X → Y} (hπ : Measurable π)
    (hmap : Measure.map π μ = ν) (hequiv : ∀ γ : Γ, ∀ᵐ x ∂μ, π (γ +ᵥ x) = γ +ᵥ π x) {k : ℕ}
    {P : Y → UnitAddCircle} (hP : Statements.IsPolynomial Γ ν k P) :
    Statements.IsPolynomial Γ μ k fun x => P (π x) := by
  refine ⟨hP.1.comp hπ, fun γ => ?_⟩
  have h1 : ∀ᵐ x ∂μ, ∀ S : Finset (Fin (k + 1)),
      π ((∑ j ∈ S, γ j) +ᵥ x) = (∑ j ∈ S, γ j) +ᵥ π x :=
    ae_all_iff.2 fun S => hequiv _
  have h2 : ∀ᵐ x ∂μ, ∑ S : Finset (Fin (k + 1)),
      ((-1 : ℤ) ^ (k + 1 - S.card)) • P ((∑ j ∈ S, γ j) +ᵥ π x) = 0 :=
    ae_of_ae_map hπ.aemeasurable (by rw [hmap]; exact hP.2 γ)
  filter_upwards [h1, h2] with x hx1 hx2
  simp only [hx1]
  exact hx2

theorem isAbramov_of_leftInverse {μ : Measure X} {ν : Measure Y} {π : X → Y} {σ : Y → X}
    (hπ : Measurable π) (hσ : Measurable σ) (hmap : Measure.map π μ = ν)
    (hσπ : ∀ᵐ x ∂μ, σ (π x) = x) (hequiv : ∀ γ : Γ, ∀ᵐ x ∂μ, π (γ +ᵥ x) = γ +ᵥ π x) {k : ℕ}
    (hY : Statements.IsAbramov Γ ν k) : Statements.IsAbramov Γ μ k := by
  intro f hf ε hε
  have hσπ' : σ ∘ π =ᵐ[μ] id := hσπ
  have hmapσ : Measure.map σ ν = μ := by
    rw [← hmap, Measure.map_map hσ hπ, Measure.map_congr hσπ', Measure.map_id]
  have hg : MemLp (f ∘ σ) 2 ν := by
    have h1 : MemLp f 2 (Measure.map σ ν) := by rwa [hmapσ]
    exact (memLp_map_measure_iff (by rw [hmapσ]; exact hf.aestronglyMeasurable)
      hσ.aemeasurable).1 h1
  obtain ⟨n, c, P, hP, hlt⟩ := hY (f ∘ σ) hg ε hε
  refine ⟨n, c, fun i x => P i (π x), fun i => isPolynomial_comp hπ hmap hequiv (hP i), ?_⟩
  have hmeas : AEStronglyMeasurable
      (fun y => (f ∘ σ) y - ∑ i, c i * (AddCircle.toCircle (P i y) : ℂ)) ν :=
    hg.aestronglyMeasurable.sub
      (measurable_sum_mul_toCircle c fun i => (hP i).1).aestronglyMeasurable
  calc eLpNorm (fun x => f x - ∑ i, c i * (AddCircle.toCircle (P i (π x)) : ℂ)) 2 μ
      = eLpNorm ((fun y => (f ∘ σ) y - ∑ i, c i * (AddCircle.toCircle (P i y) : ℂ)) ∘ π)
          2 μ := by
        refine eLpNorm_congr_ae ?_
        filter_upwards [hσπ] with x hx
        simp only [Function.comp_apply, hx]
    _ = eLpNorm (fun y => (f ∘ σ) y - ∑ i, c i * (AddCircle.toCircle (P i y) : ℂ)) 2
          (Measure.map π μ) :=
        (eLpNorm_map_measure (by rw [hmap]; exact hmeas) hπ.aemeasurable).symm
    _ < ENNReal.ofReal ε := by rw [hmap]; exact hlt

end B0182
