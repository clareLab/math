module

public import B0182.HostKra.Cube

@[expose] public section

namespace B0182

open Finset MeasureTheory
open scoped BigOperators ComplexConjugate

variable {Γ X : Type*} [AddCommGroup Γ] [MeasurableSpace X] [AddAction Γ X]
  [MeasurableConstVAdd Γ X] {μ : Measure X} [VAddInvariantMeasure Γ X μ]

def carrierFinset (H : AddSubgroup Γ) [Fintype H] : Finset Γ :=
  (univ : Finset H).map (Function.Embedding.subtype _)

theorem mem_carrierFinset (H : AddSubgroup Γ) [Fintype H] (g : Γ) :
    g ∈ carrierFinset H ↔ g ∈ H := by
  simp [carrierFinset]

variable [DecidableEq Γ]

theorem cubeAverageOn_re_nonneg [IsFiniteMeasure μ] {s : ℕ} (S : Fin (s + 1) → Finset Γ)
    (i : Fin (s + 1)) (H : AddSubgroup Γ) [Fintype H] (hS : S i = carrierFinset H)
    {f : X → ℂ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) :
    0 ≤ (cubeAverageOn μ S f).re := by
  rw [cubeAverageOn_eq_of_subgroup S i H hS hf hC, Complex.ofReal_re]
  exact expect_nonneg fun h _ => integral_nonneg fun x => by positivity

theorem cubeAverageOn_re_anti [IsFiniteMeasure μ] {s : ℕ} (S S' : Fin (s + 1) → Finset Γ)
    (i : Fin (s + 1)) (H K : AddSubgroup Γ) [Fintype H] [Fintype K] (hHK : H ≤ K)
    (hS : S i = carrierFinset H) (hS' : S' i = carrierFinset K)
    (hSS' : ∀ j, S (i.succAbove j) = S' (i.succAbove j)) {f : X → ℂ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) :
    (cubeAverageOn μ S' f).re ≤ (cubeAverageOn μ S f).re := by
  rw [cubeAverageOn_eq_of_subgroup S i H hS hf hC, cubeAverageOn_eq_of_subgroup S' i K hS' hf hC,
    Complex.ofReal_re, Complex.ofReal_re]
  have e : (fun j => S' (i.succAbove j)) = fun j => S (i.succAbove j) :=
    funext fun j => (hSS' j).symm
  rw [e]
  exact expect_le_expect fun h _ => integral_norm_sq_orbitAverage_anti H K hHK
    (measurable_cubeProduct hf h) (norm_cubeProduct_le hC h)

omit [MeasurableConstVAdd Γ X] [VAddInvariantMeasure Γ X μ] in
theorem cubeAverage_eq_re (H : AddSubgroup Γ) [Fintype H] (s : ℕ) (f : X → ℂ) :
    Statements.cubeAverage μ H s f =
      (cubeAverageOn μ (fun _ : Fin s => carrierFinset H) f).re := by
  unfold Statements.cubeAverage cubeAverageOn
  congr 1
  refine expect_nbij' (fun h j => ((h j : H) : Γ))
    (fun g j => if hg : g j ∈ carrierFinset H then (⟨g j, (mem_carrierFinset H _).1 hg⟩ : H)
      else 0) ?_ ?_ ?_ ?_ ?_
  · intro h _
    simp [Fintype.mem_piFinset, mem_carrierFinset]
  · intro g _
    exact mem_univ _
  · intro h _
    funext j
    simp [mem_carrierFinset]
  · intro g hg
    simp only [Fintype.mem_piFinset, mem_carrierFinset] at hg
    funext j
    simp [mem_carrierFinset, hg j]
  · intro h _
    rfl

theorem cubeAverage_nonneg [IsFiniteMeasure μ] (H : AddSubgroup Γ) [Fintype H] (s : ℕ)
    {f : X → ℂ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) :
    0 ≤ Statements.cubeAverage μ H (s + 1) f := by
  rw [cubeAverage_eq_re]
  exact cubeAverageOn_re_nonneg _ 0 H rfl hf hC

theorem cubeAverage_anti [IsFiniteMeasure μ] (H K : AddSubgroup Γ) [Fintype H] [Fintype K]
    (hHK : H ≤ K) (s : ℕ) {f : X → ℂ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) :
    Statements.cubeAverage μ K (s + 1) f ≤ Statements.cubeAverage μ H (s + 1) f := by
  rw [cubeAverage_eq_re, cubeAverage_eq_re]
  let T : ℕ → Fin (s + 1) → Finset Γ := fun t j =>
    if (j : ℕ) < t then carrierFinset K else carrierFinset H
  have step : ∀ t, t ≤ s + 1 → (cubeAverageOn μ (T t) f).re ≤
      (cubeAverageOn μ (T 0) f).re := by
    intro t
    induction t with
    | zero => intro _; exact le_rfl
    | succ t ih =>
      intro ht
      refine le_trans ?_ (ih (by omega))
      refine cubeAverageOn_re_anti (T t) (T (t + 1)) ⟨t, by omega⟩ H K hHK ?_ ?_ ?_ hf hC
      · simp [T]
      · simp [T]
      · intro j
        have hne : ((⟨t, by omega⟩ : Fin (s + 1)).succAbove j : ℕ) ≠ t := by
          intro h
          exact Fin.succAbove_ne (⟨t, by omega⟩ : Fin (s + 1)) j (Fin.ext h)
        simp only [T]
        congr 1
        exact propext ⟨fun h => by omega, fun h => by omega⟩
  have h0 : T 0 = fun _ => carrierFinset H := funext fun j => by simp [T]
  have hs : T (s + 1) = fun _ => carrierFinset K := funext fun j => by simp [T, j.2]
  have := step (s + 1) le_rfl
  rwa [h0, hs] at this

end B0182
