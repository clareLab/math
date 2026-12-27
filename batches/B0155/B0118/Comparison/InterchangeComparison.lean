module

public import B0118.Octopus.OctopusInequality
public import B0118.Comparison.TensorComparison

@[expose] public section

namespace B0118

open Finset

noncomputable section

def tensorPowerRepresentation (n p : ℕ) :
    Equiv.Perm (Fin n) →* Module.End ℝ ((Fin n → Fin p) → ℂ) where
  toFun g :=
    { toFun := fun ψ c => ψ (c ∘ g)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := LinearMap.ext fun _ => rfl
  map_mul' _ _ := LinearMap.ext fun _ => rfl

theorem isOrthogonal_tensorPowerRepresentation (n p : ℕ) :
    IsOrthogonal (tensorPowerRepresentation n p) := fun g f f' =>
  congrArg Complex.re (sum_comp_perm g fun c => star (f c) * f' c)

theorem swapEnergyRep_tensorPowerRepresentation {n p : ℕ} (ψ : (Fin n → Fin p) → ℂ) (i j : Fin n) :
    swapEnergyRep (tensorPowerRepresentation n p) ψ i j = swapEnergy p ψ i j :=
  rfl

theorem kronReductionInequality (p : ℕ) : KronReductionInequality p := by
  intro n ψ w hw k
  have hoct := octopus_inequality (tensorPowerRepresentation n p)
    (isOrthogonal_tensorPowerRepresentation n p) k (fun j => w k j) (fun j => hw.2.2 k j)
    (hw.2.1 k) ψ
  simp only [swapEnergyRep_tensorPowerRepresentation] at hoct
  have hsym : ∀ i, w i k = w k i := fun i => hw.1.apply k i
  have hterm : ∀ i j, w i j * swapEnergy p ψ i j -
      vertexElimination w k i j * swapEnergy p ψ i j =
      (if i = k then w k j * swapEnergy p ψ j k else 0) +
        (if j = k then w k i * swapEnergy p ψ i k else 0) -
          w k i * w k j * swapEnergy p ψ i j / ∑ a, w k a := by
    intro i j
    by_cases hik : i = k
    · subst hik
      by_cases hji : j = i
      · subst hji
        simp [vertexElimination, hw.2.1, swapEnergy_self]
      · simp [vertexElimination, hji, hw.2.1, swapEnergy_comm ψ i j]
    · by_cases hjk : j = k
      · subst hjk
        simp [vertexElimination, hik, hw.2.1, hsym i]
      · by_cases hij : i = j
        · subst hij
          simp [vertexElimination, swapEnergy_self, hik]
        · have hv : vertexElimination w k i j = w i j + w i k * w k j / ∑ a, w k a := by
            simp [vertexElimination, hik, hjk, hij]
          rw [hv, ite_eq_right hik, ite_eq_right hjk, hsym i]
          ring
  have hA : ∑ i, ∑ j, (if i = k then w k j * swapEnergy p ψ j k else 0) =
      ∑ j, w k j * swapEnergy p ψ j k := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hi
      simp [hi]
    · simp
  have hB : ∑ i, ∑ j, (if j = k then w k i * swapEnergy p ψ i k else 0) =
      ∑ j, w k j * swapEnergy p ψ j k :=
    Finset.sum_congr rfl fun i _ => by simp
  have hsum : ∑ i, ∑ j, w i j * swapEnergy p ψ i j -
      ∑ i, ∑ j, vertexElimination w k i j * swapEnergy p ψ i j =
      2 * ∑ j, w k j * swapEnergy p ψ j k -
        (∑ i, ∑ j, w k i * w k j * swapEnergy p ψ i j) / ∑ a, w k a := by
    simp only [← Finset.sum_sub_distrib]
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, hA, hB, Finset.sum_div]
    ring
  have hD : 0 ≤ ∑ j, w k j * swapEnergy p ψ j k :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hw.2.2 k j) (swapEnergy_nonneg ψ j k)
  by_cases hC : ∑ a, w k a = 0
  · rw [hC, div_zero] at hsum
    linarith
  · have hCpos : 0 < ∑ a, w k a :=
      lt_of_le_of_ne (Finset.sum_nonneg fun a _ => hw.2.2 k a) (Ne.symm hC)
    have hdiv : (∑ i, ∑ j, w k i * w k j * swapEnergy p ψ i j) / ∑ a, w k a ≤
        2 * ∑ j, w k j * swapEnergy p ψ j k := by
      rw [div_le_iff₀ hCpos]
      linarith
    linarith

theorem interchange_comparison : Statements.InterchangeComparison := by
  intro n v w hv hw h ι _ _ ρ
  have e : (146 : ℂ) • interchangeOperator ρ w - interchangeOperator ρ v =
      interchangeOperator ρ ((146 : ℝ) • w - v) := by
    rw [← smul_interchangeOperator_sub]
    norm_num
  rw [e]
  refine posSemidef_interchangeOperator _ (fun ψ => ?_) ρ
  rw [interchangeEnergy_smul_sub]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp [interchangeEnergy]
  · have hQ := sum_mul_swapEnergy_le (kronReductionInequality n) hn hv hw h ψ
    have hv2 := sum_sum_eq_two_mul_interchangeEnergy v hv.1 ψ
    have hw2 := sum_sum_eq_two_mul_interchangeEnergy w hw.1 ψ
    linarith

end

end B0118
