module

public import B0077.Measurement.Group
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace B0077

open Matrix
open scoped ComplexOrder

section Normalized

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → ℕ}

noncomputable def normalizedVector {κ : Type*} [Fintype κ] (y : κ → ℂ) : κ → ℂ :=
  (((Real.sqrt (star y ⬝ᵥ y).re)⁻¹ : ℝ) : ℂ) • y

theorem reducedState_normalizedVector (y : (∀ i, Fin (D i)) → ℂ) (A : Finset ι) :
    reducedState (normalizedVector y) A = normalizedReducedState y A := by
  rw [normalizedVector, reducedState_smul, normalizedReducedState, star_ofReal,
    ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (re_star_dotProduct_self_nonneg y)]

end Normalized

variable {m : ℕ} {D : Fin (m + 1) → ℕ} (ψ : (∀ i, Fin (D i)) → ℂ)

noncomputable def measurementProbability (B : Matrix (Fin (D 0)) (Fin (D 0)) ℂ) (z : Fin (D 0)) :
    ℝ :=
  (star (postMeasurementVector ψ B z) ⬝ᵥ postMeasurementVector ψ B z).re

theorem exists_groupBasis (g : Fin (D 0 / 2)) : ∃ β : Option (Fin 4),
    pairBasis (groupSchmidtCoefficient ψ g 0) (groupSchmidtCoefficient ψ g 1) β *
        (pairBasis (groupSchmidtCoefficient ψ g 0) (groupSchmidtCoefficient ψ g 1) β)ᴴ = 1 ∧
      (sortedEigenvalue ψ (2 * g + 1) = 0 → β = none) ∧
      ∀ C : Fin (D 0 / 2) → Matrix (Fin 2) (Fin 2) ℂ,
        C g = pairBasis (groupSchmidtCoefficient ψ g 0) (groupSchmidtCoefficient ψ g 1) β →
          2 ^ m * sortedEigenvalue ψ (2 * g + 1) / 180 ≤
            Real.log 2 * ∑ A : Finset (Fin m), groupHolevoQuantity ψ C g A := by
  rcases (sortedEigenvalue_nonneg ψ (2 * g + 1)).eq_or_lt with h | hg
  · refine ⟨none, by simp [pairBasis], fun _ => rfl, fun C _ => ?_⟩
    rw [← h, mul_zero, zero_div]
    exact mul_nonneg (Real.log_nonneg one_le_two)
      (Finset.sum_nonneg fun A _ => groupHolevoQuantity_nonneg ψ C g A)
  · obtain ⟨h₁, h₂, h₁₂⟩ := orthonormal_normalizedSchmidtVector hg
    have hst := sum_sq_groupSchmidtCoefficient hg
    obtain ⟨β, hβ⟩ := exists_pairBasis_holevoQuantity (ι := Fin m) h₁ h₂ h₁₂
      (pos_groupSchmidtCoefficient hg 0) (pos_groupSchmidtCoefficient hg 1) hst
    refine ⟨β, pairBasis_mul_conjTranspose hst β, fun h => absurd h hg.ne', fun C hC => ?_⟩
    simp only [groupHolevoQuantity_eq hg hC, ← Finset.mul_sum]
    rw [Fintype.card_fin] at hβ
    have hP := pos_groupWeight hg
    have hle : sortedEigenvalue ψ (2 * g + 1) ≤ sortedEigenvalue ψ (2 * g) :=
      antitone_sortedEigenvalue ψ (Nat.le_succ _)
    have hprod : sortedEigenvalue ψ (2 * g + 1) / 2 ≤ groupWeight ψ g *
        (groupSchmidtCoefficient ψ g 0 ^ 2 * groupSchmidtCoefficient ψ g 1 ^ 2) := by
      rw [sq_groupSchmidtCoefficient hg, sq_groupSchmidtCoefficient hg, two_mul_add_zero,
        two_mul_add_one]
      have hP' := hP.ne'
      have e : groupWeight ψ g * (sortedEigenvalue ψ (2 * g) / groupWeight ψ g *
          (sortedEigenvalue ψ (2 * g + 1) / groupWeight ψ g)) =
          sortedEigenvalue ψ (2 * g) * sortedEigenvalue ψ (2 * g + 1) / groupWeight ψ g := by
        field_simp
      rw [e, div_le_div_iff₀ two_pos hP, groupWeight]
      nlinarith [mul_le_mul_of_nonneg_left hle hg.le]
    have h2 : (0 : ℝ) ≤ 2 ^ m := by positivity
    calc 2 ^ m * sortedEigenvalue ψ (2 * g + 1) / 180
        ≤ groupWeight ψ g * (2 ^ m * (groupSchmidtCoefficient ψ g 0 ^ 2 *
          groupSchmidtCoefficient ψ g 1 ^ 2) / 90) := by
          nlinarith [mul_le_mul_of_nonneg_left hprod h2]
      _ ≤ groupWeight ψ g * (Real.log 2 * ∑ A : Finset (Fin m), holevoQuantity
          (groupSchmidtCoefficient ψ g 0) (groupSchmidtCoefficient ψ g 1) β
          (normalizedSchmidtVector ψ (Sum.inl (g, 0)))
          (normalizedSchmidtVector ψ (Sum.inl (g, 1))) A) :=
          mul_le_mul_of_nonneg_left hβ hP.le
      _ = _ := by ring

theorem sum_range_sortedEigenvalue_le (k : ℕ) :
    ∑ j ∈ Finset.range (2 * k), sortedEigenvalue ψ (j + 1) ≤
      2 * ∑ g ∈ Finset.range k, sortedEigenvalue ψ (2 * g + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ]
    have := antitone_sortedEigenvalue ψ (show 2 * k + 1 ≤ 2 * k + 1 + 1 by omega)
    linarith

variable {ψ} (hψ : star ψ ⬝ᵥ ψ = 1)
include hψ

theorem one_sub_sortedEigenvalue_le (hD : 1 ≤ D 0) :
    1 - sortedEigenvalue ψ 0 ≤ 2 * ∑ g : Fin (D 0 / 2), sortedEigenvalue ψ (2 * g + 1) := by
  have h := sum_sortedEigenvalue ψ hψ
  obtain ⟨k, hk⟩ : ∃ k, D 0 = k + 1 := ⟨D 0 - 1, by omega⟩
  rw [hk, Finset.sum_range_succ'] at h
  rw [Fin.sum_univ_eq_sum_range (fun g => sortedEigenvalue ψ (2 * g + 1)) (D 0 / 2)]
  have hsub : ∑ j ∈ Finset.range k, sortedEigenvalue ψ (j + 1) ≤
      ∑ j ∈ Finset.range (2 * (D 0 / 2)), sortedEigenvalue ψ (j + 1) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by omega))
      fun j _ _ => sortedEigenvalue_nonneg ψ _
  linarith [sum_range_sortedEigenvalue_le ψ (D 0 / 2)]

theorem sortedEigenvalue_zero_le_one (hD : 1 ≤ D 0) : sortedEigenvalue ψ 0 ≤ 1 := by
  rw [← sum_sortedEigenvalue ψ hψ]
  exact Finset.single_le_sum (fun j _ => sortedEigenvalue_nonneg ψ j)
    (Finset.mem_range.mpr (by omega))

theorem sortedEigenvalue_zero_add_one_le (hD : 2 ≤ D 0) :
    sortedEigenvalue ψ 0 + sortedEigenvalue ψ 1 ≤ 1 := by
  rw [← sum_sortedEigenvalue ψ hψ]
  have h := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hD)
    fun j _ _ => sortedEigenvalue_nonneg ψ j
  simpa [Finset.sum_range_succ] using h

theorem exists_compositeBasis (hD : 1 ≤ D 0) :
    ∃ C : Fin (D 0 / 2) → Matrix (Fin 2) (Fin 2) ℂ, (∀ g, C g * (C g)ᴴ = 1) ∧
      2 ^ m * (1 - sortedEigenvalue ψ 0) / 360 ≤
        Real.log 2 * ∑ A : Finset (Fin m), ∑ g, groupHolevoQuantity ψ C g A ∧
      ∃ c, 1 - outcomeWeight ψ C c ≤ 2 * (1 - sortedEigenvalue ψ 0) := by
  choose β hβ using exists_groupBasis ψ
  obtain ⟨C, hCdef⟩ : ∃ C : Fin (D 0 / 2) → Matrix (Fin 2) (Fin 2) ℂ, ∀ g,
      C g = pairBasis (groupSchmidtCoefficient ψ g 0) (groupSchmidtCoefficient ψ g 1) (β g) :=
    ⟨_, fun g => rfl⟩
  refine ⟨C, fun g => by rw [hCdef]; exact (hβ g).1, ?_, ?_⟩
  · have hsum := Finset.sum_le_sum fun g (_ : g ∈ Finset.univ) => (hβ g).2.2 C (hCdef g)
    have e1 : ∑ g : Fin (D 0 / 2), 2 ^ m * sortedEigenvalue ψ (2 * g + 1) / 180 =
        2 ^ m * (∑ g : Fin (D 0 / 2), sortedEigenvalue ψ (2 * g + 1)) / 180 := by
      rw [Finset.mul_sum, Finset.sum_div]
    rw [e1, ← Finset.mul_sum, Finset.sum_comm] at hsum
    have h1 := mul_le_mul_of_nonneg_left (one_sub_sortedEigenvalue_le hψ hD)
      (by positivity : (0 : ℝ) ≤ 2 ^ m)
    linarith
  · rcases Nat.lt_or_ge (D 0) 2 with h2 | h2
    · have hmod : 0 < D 0 % 2 := by omega
      refine ⟨Sum.inr ⟨0, hmod⟩, ?_⟩
      have e : D 0 / 2 * 2 + ((⟨0, hmod⟩ : Fin (D 0 % 2)) : ℕ) = 0 := by
        show D 0 / 2 * 2 + 0 = 0
        omega
      rw [outcomeWeight, outcomeVector, postMeasurementVector_inr, star_schmidtVector_dotProduct,
        ite_eq_left rfl, Complex.ofReal_re, outcomeEquiv_inr, e]
      linarith [sortedEigenvalue_zero_le_one hψ hD]
    · have hk : 0 < D 0 / 2 := by omega
      obtain ⟨g₀, hg₀⟩ : ∃ g₀ : Fin (D 0 / 2), (g₀ : ℕ) = 0 := ⟨⟨0, hk⟩, rfl⟩
      have hsum2 := sortedEigenvalue_zero_add_one_le hψ h2
      rcases (sortedEigenvalue_nonneg ψ (2 * g₀ + 1)).eq_or_lt with h | hg
      · have hβ0 : β g₀ = none := (hβ g₀).2.1 h.symm
        refine ⟨Sum.inl (g₀, 0), ?_⟩
        have hC0 : pairBasis (groupSchmidtCoefficient ψ g₀ 0) (groupSchmidtCoefficient ψ g₀ 1)
            (β g₀) = 1 := by
          rw [hβ0]
          rfl
        rw [outcomeWeight, outcomeVector, postMeasurementVector_inl, hCdef, hC0,
          Matrix.one_apply_eq,
          Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), star_one, star_zero, one_smul,
          zero_smul, add_zero, star_schmidtVector_dotProduct, ite_eq_left rfl, Complex.ofReal_re,
          sortedEigenvalue_inl, two_mul_add_zero, hg₀, mul_zero]
        linarith [sortedEigenvalue_zero_le_one hψ hD]
      · obtain ⟨a, ha⟩ := exists_sub_le_pairWeight (sum_sq_groupSchmidtCoefficient hg) (β g₀)
        refine ⟨Sum.inl (g₀, a), ?_⟩
        rw [outcomeWeight_inl hg (hCdef g₀) a]
        have hP := pos_groupWeight hg
        have h3 := mul_le_mul_of_nonneg_left ha hP.le
        rw [sq_groupSchmidtCoefficient hg, sq_groupSchmidtCoefficient hg, two_mul_add_zero,
          two_mul_add_one] at h3
        have hP' := hP.ne'
        have e : groupWeight ψ g₀ * (sortedEigenvalue ψ (2 * g₀) / groupWeight ψ g₀ -
            sortedEigenvalue ψ (2 * g₀ + 1) / groupWeight ψ g₀) =
            sortedEigenvalue ψ (2 * g₀) - sortedEigenvalue ψ (2 * g₀ + 1) := by
          field_simp
        rw [e, hg₀, mul_zero, zero_add] at h3
        linarith

theorem exists_siteBasis (hD : 1 ≤ D 0) :
    ∃ B : Matrix (Fin (D 0)) (Fin (D 0)) ℂ, B * Bᴴ = 1 ∧ ∃ z₁,
      1 - measurementProbability ψ B z₁ ≤ 500 * (averageEntanglementEntropy ψ -
        ∑ z, measurementProbability ψ B z *
          averageEntanglementEntropy (normalizedVector (postMeasurementVector ψ B z))) := by
  obtain ⟨C, hC, hbound, c, hc⟩ := exists_compositeBasis hψ hD
  have hB := compositeBasis_mul_conjTranspose ψ C hC
  refine ⟨compositeBasis ψ C, hB, outcomeEquiv (D 0) c, ?_⟩
  have hc' : 1 - measurementProbability ψ (compositeBasis ψ C) (outcomeEquiv (D 0) c) ≤
      2 * (1 - sortedEigenvalue ψ 0) := hc
  have hE : averageEntanglementEntropy ψ = (∑ A : Finset (Fin m), vonNeumannEntropy
      (∑ z, reducedState (postMeasurementVector ψ (compositeBasis ψ C) z) A)) / 2 ^ m := by
    rw [averageEntanglementEntropy_succ]
    congr 1
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [reducedState_map_succ, ← sum_reducedState_postMeasurementVector ψ _ hB A]
    exact vonNeumannEntropy_submatrix (Equiv.ofBijective _ (restrictSucc_bijective A))
      (posSemidef_sum _ fun z _ => posSemidef_reducedState _ A).1
  have hEz : ∀ y : (∀ i : Fin m, Fin (D i.succ)) → ℂ,
      averageEntanglementEntropy (normalizedVector y) =
        (∑ A : Finset (Fin m), vonNeumannEntropy (normalizedReducedState y A)) / 2 ^ m := by
    intro y
    simp only [averageEntanglementEntropy, reducedState_normalizedVector, Fintype.card_fin]
  have hΔ : averageEntanglementEntropy ψ - ∑ z, measurementProbability ψ (compositeBasis ψ C) z *
      averageEntanglementEntropy (normalizedVector (postMeasurementVector ψ (compositeBasis ψ C) z))
        = (∑ A : Finset (Fin m), (vonNeumannEntropy
          (∑ z, reducedState (postMeasurementVector ψ (compositeBasis ψ C) z) A) -
            ∑ z, measurementProbability ψ (compositeBasis ψ C) z * vonNeumannEntropy
              (normalizedReducedState (postMeasurementVector ψ (compositeBasis ψ C) z) A))) /
          2 ^ m := by
    rw [hE, Finset.sum_sub_distrib, sub_div]
    congr 1
    simp only [hEz, mul_div_assoc', Finset.mul_sum, ← Finset.sum_div]
    rw [Finset.sum_comm]
  have hχ := Finset.sum_le_sum fun A (_ : A ∈ Finset.univ) =>
    sum_groupHolevoQuantity_le ψ C hψ hC A
  rw [hΔ]
  set T := ∑ A : Finset (Fin m), (vonNeumannEntropy
    (∑ z, reducedState (postMeasurementVector ψ (compositeBasis ψ C) z) A) -
      ∑ z, measurementProbability ψ (compositeBasis ψ C) z * vonNeumannEntropy
        (normalizedReducedState (postMeasurementVector ψ (compositeBasis ψ C) z) A)) with hT
  have hχ' : ∑ A : Finset (Fin m), ∑ g, groupHolevoQuantity ψ C g A ≤ T := hχ
  have hl0 := Real.log_pos one_lt_two
  have hl : Real.log 2 < 25 / 36 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have h2 : (0 : ℝ) < 2 ^ m := by positivity
  have hX := sortedEigenvalue_zero_le_one hψ hD
  have hu : (1 - sortedEigenvalue ψ 0) / 360 ≤ Real.log 2 * (T / 2 ^ m) := by
    rw [mul_div_assoc', le_div_iff₀ h2]
    nlinarith [mul_le_mul_of_nonneg_left hχ' hl0.le]
  have hu0 : 0 ≤ T / 2 ^ m := by
    by_contra hneg
    have hneg' := not_le.mp hneg
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hl.le hu0]

end B0077
