module

public import B0182.HostKra.Seminorm

@[expose] public section

namespace B0182

open Finset MeasureTheory Filter Topology
open scoped BigOperators ComplexConjugate

theorem iterate_conj_mul (n : ℕ) (u v : ℂ) :
    (starRingEnd ℂ)^[n] (u * v) = (starRingEnd ℂ)^[n] u * (starRingEnd ℂ)^[n] v := by
  induction n generalizing u v with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, map_mul]

theorem iterate_conj_conj (n : ℕ) (u : ℂ) :
    (starRingEnd ℂ)^[n] (conj u) = conj ((starRingEnd ℂ)^[n] u) :=
  (Function.iterate_succ_apply _ n u).symm.trans (Function.iterate_succ_apply' _ n u)

theorem re_expect {ι : Type*} (s : Finset ι) (F : ι → ℂ) :
    (𝔼 i ∈ s, F i).re = 𝔼 i ∈ s, (F i).re := by
  rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, Complex.div_natCast_re,
    Complex.re_sum]

variable {Γ X : Type*} [AddCommGroup Γ] [MeasurableSpace X] [AddAction Γ X]
  [MeasurableConstVAdd Γ X] {μ : Measure X} [VAddInvariantMeasure Γ X μ]

noncomputable def multiplicativeDerivative (f : X → ℂ) (a : Γ) (x : X) : ℂ :=
  f x * conj (f (a +ᵥ x))

omit [VAddInvariantMeasure Γ X μ] in
theorem measurable_multiplicativeDerivative {f : X → ℂ} (hf : Measurable f) (a : Γ) :
    Measurable (multiplicativeDerivative f a) :=
  hf.mul (Complex.continuous_conj.measurable.comp (hf.comp (measurable_const_vadd a)))

omit [MeasurableSpace X] [MeasurableConstVAdd Γ X] [VAddInvariantMeasure Γ X μ] in
theorem norm_multiplicativeDerivative_le {f : X → ℂ} {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) (a : Γ)
    (x : X) : ‖multiplicativeDerivative f a x‖ ≤ C * C := by
  rw [multiplicativeDerivative, norm_mul, Complex.norm_conj]
  exact mul_le_mul (hC _) (hC _) (norm_nonneg _) ((norm_nonneg _).trans (hC x))

omit [MeasurableSpace X] [MeasurableConstVAdd Γ X] [VAddInvariantMeasure Γ X μ] in
theorem cubeProduct_multiplicativeDerivative {s : ℕ} (f : X → ℂ) (a : Γ) (h : Fin s → Γ)
    (x : X) :
    cubeProduct (multiplicativeDerivative f a) h x =
      cubeProduct f (Fin.insertNth (α := fun _ => Γ) (Fin.last s) a h) x := by
  rw [cubeProduct_insertNth]
  unfold cubeProduct multiplicativeDerivative
  rw [map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun ω _ => ?_
  rw [iterate_conj_mul, iterate_conj_conj, vadd_vadd, vadd_vadd, add_comm a]

theorem tendsto_expect_ghkPow_multiplicativeDerivative [IsFiniteMeasure μ]
    (E : ℕ → AddSubgroup Γ) [∀ n, Fintype (E n)] (hE : Monotone E)
    (hcover : ∀ γ : Γ, ∃ n, γ ∈ E n) (s : ℕ) {f : X → ℂ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ x, ‖f x‖ ≤ C) :
    Tendsto (fun n => 𝔼 a ∈ carrierFinset (E n),
        Statements.ghkPow (Γ := Γ) μ (s + 1) (multiplicativeDerivative f a)) atTop
      (𝓝 (Statements.ghkPow (Γ := Γ) μ (s + 1 + 1) f)) := by
  classical
  have hdm := measurable_multiplicativeDerivative (Γ := Γ) hf
  have hdC := norm_multiplicativeDerivative_le (Γ := Γ) hC
  set T : ℕ → ℕ → Fin (s + 1 + 1) → Finset Γ := fun m n j =>
    if j = Fin.last (s + 1) then carrierFinset (E n) else carrierFinset (E m) with hT
  set A : ℕ → ℕ → ℝ := fun m n => 𝔼 a ∈ carrierFinset (E n),
    Statements.cubeAverage μ (E m) (s + 1) (multiplicativeDerivative f a) with hA
  have hTl : ∀ m n, T m n (Fin.last (s + 1)) = carrierFinset (E n) := fun m n => by
    simp [hT]
  have hTs : ∀ m n j, T m n ((Fin.last (s + 1)).succAbove j) = carrierFinset (E m) :=
    fun m n j => by simp [hT]
  have havg : ∀ m n, A m n = (cubeAverageOn μ (T m n) f).re := by
    intro m n
    rw [hA]
    simp only
    unfold cubeAverageOn
    rw [expect_piFinset_insertNth (Fin.last (s + 1)), hTl, re_expect]
    refine Finset.expect_congr rfl fun a _ => ?_
    rw [cubeAverage_eq_re]
    unfold cubeAverageOn
    simp only [hTs, cubeProduct_multiplicativeDerivative]
  have antiN : ∀ m, Antitone fun n => A m n := by
    intro m n n' hnn'
    show A m n' ≤ A m n
    rw [havg, havg]
    exact cubeAverageOn_re_anti (T m n) (T m n') (Fin.last (s + 1)) (E n) (E n') (hE hnn')
      (hTl m n) (hTl m n') (fun j => by rw [hTs, hTs]) hf hC
  have antiM : ∀ n, Antitone fun m => A m n := by
    intro n m m' hmm'
    simp only [hA]
    exact expect_le_expect fun a _ => cubeAverage_anti (E m) (E m') (hE hmm') s (hdm a) (hdC a)
  have diag : ∀ n, A n n = Statements.cubeAverage μ (E n) (s + 1 + 1) f := by
    intro n
    rw [havg, cubeAverage_eq_re]
    congr 2
    funext j
    simp [hT]
  have hL : ∀ n, Tendsto (fun m => A m n) atTop (𝓝 (𝔼 a ∈ carrierFinset (E n),
      Statements.ghkPow (Γ := Γ) μ (s + 1) (multiplicativeDerivative f a))) := by
    intro n
    rw [hA]
    simp only [Finset.expect_eq_sum_div_card]
    exact (tendsto_finsetSum _ fun a _ =>
      tendsto_cubeAverage_ghkPow E hE hcover s (hdm a) (hdC a)).div_const _
  have hlow : ∀ n, Statements.ghkPow (Γ := Γ) μ (s + 1 + 1) f ≤ 𝔼 a ∈ carrierFinset (E n),
      Statements.ghkPow (Γ := Γ) μ (s + 1) (multiplicativeDerivative f a) := by
    intro n
    refine ge_of_tendsto' (hL n) fun m => ?_
    calc Statements.ghkPow (Γ := Γ) μ (s + 1 + 1) f
        ≤ Statements.cubeAverage μ (E (max m n)) (s + 1 + 1) f :=
          ghkPow_le_cubeAverage (E (max m n)) (s + 1) hf hC
      _ = A (max m n) (max m n) := (diag _).symm
      _ ≤ A m (max m n) := antiM _ (le_max_left m n)
      _ ≤ A m n := antiN m (le_max_right m n)
  have hup : ∀ n, 𝔼 a ∈ carrierFinset (E n),
      Statements.ghkPow (Γ := Γ) μ (s + 1) (multiplicativeDerivative f a) ≤
        Statements.cubeAverage μ (E n) (s + 1 + 1) f := by
    intro n
    rw [← diag]
    exact (antiM n).le_of_tendsto (hL n) n
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_cubeAverage_ghkPow E hE hcover (s + 1) hf hC) hlow hup

end B0182
