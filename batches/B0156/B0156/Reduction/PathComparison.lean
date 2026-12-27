module

public import B0156.Graph.UnderlyingGraph
public import B0156.Sampling.BlockSampling

@[expose] public section

namespace B0156

open Matrix Finset

variable {n : ℕ}

lemma exchangeForm_nonneg (s : Fin n → ℝ) {E : Finset (Fin n × Fin n)} {w : Fin n × Fin n → ℝ}
    (hw : ∀ T ∈ E, 0 ≤ w T) (ψ : Config n → ℂ) : 0 ≤ exchangeForm s E w ψ :=
  sum_nonneg fun T hT => mul_nonneg (hw T hT) (exchangeEnergy_nonneg s ψ T.1 T.2)

theorem exchangeEnergy_le_of_reachable {K C : ℝ} (hC : 0 ≤ C) (hCB : ComparisonBound n K C)
    {s : Fin n → ℝ} (hs : ∀ i, 1 ≤ s i ∧ s i ≤ K) {E : Finset (Fin n × Fin n)}
    (hE : DistinctPairs E) {w₀ : Fin n × Fin n → ℝ} {a : ℝ} (ha : 0 < a)
    (hw : ∀ T ∈ E, a ≤ w₀ T) {x y : Fin n} (hxy : (underlyingGraph E).Reachable x y)
    (ψ : Config n → ℂ) :
    exchangeEnergy s ψ x y ≤ C * n / a * exchangeForm s E w₀ ψ := by
  have hw0 : ∀ T ∈ E, 0 ≤ w₀ T := fun T hT => ha.le.trans (hw T hT)
  have hF0 := exchangeForm_nonneg s hw0 ψ
  by_cases h : x = y
  · rw [h, exchangeEnergy_self]
    have : 0 ≤ C * n / a := by positivity
    positivity
  have hP : DistinctPairs ({(x, y)} : Finset (Fin n × Fin n)) := fun T hT => by
    rw [mem_singleton] at hT
    rw [hT]
    exact h
  have hu := isWeight_symmetricWeight hP (w := 1) fun _ _ => zero_le_one
  have hw' := isWeight_symmetricWeight hE (w := fun T => n / a * w₀ T)
    fun T hT => mul_nonneg (by positivity) (hw0 T hT)
  have hen : ∀ f, energy (symmetricWeight {(x, y)} 1) f ≤
      energy (symmetricWeight E fun T => n / a * w₀ T) f := fun f => by
    simp only [energy_symmetricWeight, sum_singleton, Pi.one_apply, one_mul]
    have h1 := sq_sub_le_of_reachable hxy f
    have h2 : (n : ℝ) * ∑ T ∈ E, (f T.1 - f T.2) ^ 2 ≤
        ∑ T ∈ E, n / a * w₀ T * (f T.1 - f T.2) ^ 2 := by
      rw [mul_sum]
      refine sum_le_sum fun T hT => ?_
      have h3 : (n : ℝ) ≤ n / a * w₀ T := by
        rw [div_mul_eq_mul_div, le_div_iff₀ ha]
        exact mul_le_mul_of_nonneg_left (hw T hT) (Nat.cast_nonneg _)
      exact mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
    linarith
  have key := hCB s hs _ _ hu hw' hen ψ
  rw [sum_sum_symmetricWeight_exchangeEnergy, sum_sum_symmetricWeight_exchangeEnergy] at key
  have e1 : exchangeForm s {(x, y)} 1 ψ = exchangeEnergy s ψ x y := by
    unfold exchangeForm
    simp only [sum_singleton, Pi.one_apply, one_mul]
  have e2 : exchangeForm s E (fun T => n / a * w₀ T) ψ = n / a * exchangeForm s E w₀ ψ := by
    unfold exchangeForm
    rw [mul_sum]
    exact sum_congr rfl fun T _ => by ring
  rw [e1, e2] at key
  have e3 : C * (2 * (n / a * exchangeForm s E w₀ ψ)) =
      2 * (C * n / a * exchangeForm s E w₀ ψ) := by
    ring
  linarith

end B0156
