module

public import B0187.Envelope.Generators

@[expose] public section

namespace B0187

noncomputable section

open Finsupp

universe u v

variable {A : Type u} [Ring A]

def matrixUnit (i j : Fin 4) : Operator A :=
  translation ((i : ℤ) - j) * residueProjection 2 ((j : ℤ) + 1)

theorem matrixUnit_single (i j : Fin 4) (y : ℤ) (a : A) :
    (matrixUnit i j : Operator A) (single y a) =
      if (4 : ℤ) ∣ y - ((j : ℤ) + 1) then single (y + ((i : ℤ) - j)) a else 0 := by
  have h4 : (2 : ℤ) ^ 2 = 4 := by norm_num
  simp only [matrixUnit, mul_apply_eq_comp, residueProjection, diagonal_single,
    translation_single, h4]
  split_ifs <;> simp

theorem matrixUnit_mul (i j k l : Fin 4) :
    (matrixUnit i j * matrixUnit k l : Operator A) = if j = k then matrixUnit i l else 0 := by
  refine Operator.ext_single fun y => ?_
  have hj := j.isLt
  have hk := k.isLt
  rw [mul_apply_eq_comp, matrixUnit_single k l]
  by_cases hjk : j = k
  · subst hjk
    rw [ite_eq_left rfl, matrixUnit_single i l]
    by_cases h₁ : (4 : ℤ) ∣ y - ((l : ℤ) + 1)
    · rw [ite_eq_left h₁, ite_eq_left h₁, matrixUnit_single, ite_eq_left (by omega)]
      congr 1
      ring
    · rw [ite_eq_right h₁, ite_eq_right h₁, map_zero]
  · rw [ite_eq_right hjk, LinearMap.zero_apply]
    have hjk' : (j : ℕ) ≠ k := fun h => hjk (Fin.ext h)
    by_cases h₁ : (4 : ℤ) ∣ y - ((l : ℤ) + 1)
    · rw [ite_eq_left h₁, matrixUnit_single, ite_eq_right (by omega)]
    · rw [ite_eq_right h₁, map_zero]

theorem matrixUnit_mul_assoc (i j k l : Fin 4) (X : Operator A) :
    matrixUnit i j * (matrixUnit k l * X) = if j = k then matrixUnit i l * X else 0 := by
  rw [← mul_assoc, matrixUnit_mul]
  split_ifs <;> simp

def firstGenerator : Operator A := matrixUnit 0 1 + matrixUnit 1 2 + matrixUnit 2 3

def cornerEntries (β : ℕ → A) : Operator A :=
  matrixUnit 0 0 * translation 4 * matrixUnit 0 1 +
    matrixUnit 0 0 * translation (-4) * matrixUnit 0 2 +
    matrixUnit 1 0 * parityProjection * matrixUnit 0 3 +
    matrixUnit 2 0 * dyadicShift β * matrixUnit 0 3

def secondGenerator (β : ℕ → A) : Operator A := matrixUnit 3 0 + cornerEntries β

theorem firstGenerator_cube :
    (firstGenerator * (firstGenerator * firstGenerator) : Operator A) = matrixUnit 0 3 := by
  simp [firstGenerator, mul_add, add_mul, matrixUnit_mul]

theorem secondGenerator_mul_mul (β : ℕ → A) :
    secondGenerator β * (matrixUnit 0 3 * secondGenerator β) = matrixUnit 3 0 := by
  simp [secondGenerator, cornerEntries, mul_add, add_mul, mul_assoc, matrixUnit_mul,
    matrixUnit_mul_assoc]

theorem firstGenerator_mul_unit (i : Fin 4) (hi : i ≠ 0) :
    (firstGenerator * matrixUnit i 0 : Operator A) = matrixUnit (i - 1) 0 := by
  fin_cases i <;> simp_all [firstGenerator, add_mul, matrixUnit_mul]

theorem unit_mul_firstGenerator (i j : Fin 4) (hj : j ≠ 3) :
    (matrixUnit i j * firstGenerator : Operator A) = matrixUnit i (j + 1) := by
  fin_cases j <;> simp_all [firstGenerator, mul_add, matrixUnit_mul]

theorem corner_translation (β : ℕ → A) :
    matrixUnit 0 0 * cornerEntries β * matrixUnit 1 0 =
      matrixUnit 0 0 * translation 4 * matrixUnit 0 0 := by
  simp [cornerEntries, mul_add, add_mul, mul_assoc, matrixUnit_mul, matrixUnit_mul_assoc]

theorem corner_translation_neg (β : ℕ → A) :
    matrixUnit 0 0 * cornerEntries β * matrixUnit 2 0 =
      matrixUnit 0 0 * translation (-4) * matrixUnit 0 0 := by
  simp [cornerEntries, mul_add, add_mul, mul_assoc, matrixUnit_mul, matrixUnit_mul_assoc]

theorem corner_parity (β : ℕ → A) :
    matrixUnit 0 1 * cornerEntries β * matrixUnit 3 0 =
      matrixUnit 0 0 * parityProjection * matrixUnit 0 0 := by
  simp [cornerEntries, mul_add, mul_assoc, matrixUnit_mul, matrixUnit_mul_assoc]

theorem corner_shift (β : ℕ → A) :
    matrixUnit 0 2 * cornerEntries β * matrixUnit 3 0 =
      matrixUnit 0 0 * dyadicShift β * matrixUnit 0 0 := by
  simp [cornerEntries, mul_add, mul_assoc, matrixUnit_mul, matrixUnit_mul_assoc]

theorem residue_cases (y : ℤ) : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3 := by omega

theorem translation_one_eq_units :
    (translation 1 : Operator A) = matrixUnit 1 0 + matrixUnit 2 1 + matrixUnit 3 2 +
      matrixUnit 0 0 * translation 4 * matrixUnit 0 0 * matrixUnit 0 3 := by
  refine Operator.ext_single fun y => ?_
  rcases residue_cases y with hr | hr | hr | hr <;>
  simp (disch := omega) [mul_apply_eq_comp, matrixUnit_single, ite_eq_left, ite_eq_right,
    add_assoc]

theorem translation_neg_one_eq_units :
    (translation (-1) : Operator A) = matrixUnit 0 1 + matrixUnit 1 2 + matrixUnit 2 3 +
      matrixUnit 3 0 * (matrixUnit 0 0 * translation (-4) * matrixUnit 0 0) := by
  refine Operator.ext_single fun y => ?_
  rcases residue_cases y with hr | hr | hr | hr <;>
  simp (disch := omega) [mul_apply_eq_comp, matrixUnit_single, ite_eq_left, ite_eq_right,
    add_assoc]

theorem twoAdicValuation_eq_zero_of_emod {y : ℤ} (h : ¬ (2 : ℤ) ∣ 3 * y + 1) :
    twoAdicValuation y = 0 :=
  (twoAdicValuation_eq_iff 0 y).2 ⟨by simp, by simpa using h⟩

theorem twoAdicValuation_eq_one_of_emod {y : ℤ} (h₁ : (2 : ℤ) ∣ 3 * y + 1)
    (h₂ : ¬ (4 : ℤ) ∣ 3 * y + 1) : twoAdicValuation y = 1 :=
  (twoAdicValuation_eq_iff 1 y).2 ⟨by simpa using h₁, by norm_num; exact h₂⟩

theorem parityProjection_eq_units :
    (parityProjection : Operator A) = matrixUnit 0 0 * parityProjection * matrixUnit 0 0 +
      matrixUnit 1 1 + matrixUnit 3 3 := by
  refine Operator.ext_single fun y => ?_
  rcases residue_cases y with hr | hr | hr | hr
  · simp (disch := omega) [parityProjection, mul_apply_eq_comp, matrixUnit_single, ite_eq_left,
      ite_eq_right, twoAdicValuation_eq_zero_of_emod (y := y) (by omega)]
  · simp (disch := omega) [parityProjection, mul_apply_eq_comp, matrixUnit_single, ite_eq_left,
      ite_eq_right]
  · simp (disch := omega) [parityProjection, mul_apply_eq_comp, matrixUnit_single, ite_eq_left,
      ite_eq_right, twoAdicValuation_eq_zero_of_emod (y := y) (by omega)]
  · simp (disch := omega) [parityProjection, mul_apply_eq_comp, matrixUnit_single, ite_eq_right,
      twoAdicValuation_eq_one_of_emod (y := y) (by omega) (by omega)]

theorem dyadicShift_eq_units (β : ℕ → A) (hβ : ∀ e, e < 2 → β e = 0) :
    dyadicShift β = matrixUnit 0 0 * dyadicShift β * matrixUnit 0 0 := by
  refine Operator.ext_single fun y => ?_
  simp only [mul_apply_eq_comp, matrixUnit_single]
  by_cases hy : (4 : ℤ) ∣ y - (((0 : Fin 4) : ℤ) + 1)
  · rw [ite_eq_left hy]
    have h4 : (2 : ℤ) ^ 2 ∣ 3 * y + 1 := by
      norm_num at hy ⊢
      omega
    have hv := (pow_dvd_iff_le_twoAdicValuation 2 y).1 h4
    have hp : (4 : ℤ) ∣ 2 ^ (twoAdicValuation y + 1) := by
      have := pow_dvd_pow (2 : ℤ) (show 2 ≤ twoAdicValuation y + 1 by omega)
      norm_num at this
      exact this
    simp only [dyadicShift, weightedShift_single, mul_one, matrixUnit_single]
    norm_num at hy ⊢
    intro h
    exact absurd (by omega) h
  · rw [ite_eq_right hy, map_zero, map_zero]
    have h4 : ¬ (2 : ℤ) ^ 2 ∣ 3 * y + 1 := by
      norm_num at hy ⊢
      omega
    have hv : twoAdicValuation y < 2 := by
      rw [pow_dvd_iff_le_twoAdicValuation] at h4
      omega
    simp only [dyadicShift, weightedShift_single, mul_one]
    split_ifs
    · rw [hβ _ hv, single_zero]
    · rw [single_zero]

section Subring

variable (S : Subring (Operator A))

theorem matrixUnit_mem (h₁ : translation 1 ∈ S) (h₂ : translation (-1) ∈ S)
    (hE : parityProjection ∈ S) (i j : Fin 4) : (matrixUnit i j : Operator A) ∈ S :=
  S.mul_mem (translation_mem S h₁ h₂ _) (residueProjection_mem S h₁ h₂ hE _ _)

theorem firstGenerator_mem (h₁ : translation 1 ∈ S) (h₂ : translation (-1) ∈ S)
    (hE : parityProjection ∈ S) : (firstGenerator : Operator A) ∈ S :=
  S.add_mem (S.add_mem (matrixUnit_mem S h₁ h₂ hE _ _) (matrixUnit_mem S h₁ h₂ hE _ _))
    (matrixUnit_mem S h₁ h₂ hE _ _)

theorem secondGenerator_mem (β : ℕ → A) (hgen : envelopeGenerators β ⊆ S) :
    secondGenerator β ∈ S := by
  have h₁ : translation 1 ∈ S := hgen (by simp [envelopeGenerators])
  have h₂ : translation (-1) ∈ S := hgen (by simp [envelopeGenerators])
  have hE : parityProjection ∈ S := hgen (by simp [envelopeGenerators])
  have hZ : dyadicShift β ∈ S := hgen (by simp [envelopeGenerators])
  have hu := matrixUnit_mem S h₁ h₂ hE
  have ht := translation_mem S h₁ h₂
  exact S.add_mem (hu _ _) (S.add_mem (S.add_mem (S.add_mem
    (S.mul_mem (S.mul_mem (hu _ _) (ht _)) (hu _ _))
    (S.mul_mem (S.mul_mem (hu _ _) (ht _)) (hu _ _)))
    (S.mul_mem (S.mul_mem (hu _ _) hE) (hu _ _)))
    (S.mul_mem (S.mul_mem (hu _ _) hZ) (hu _ _)))

theorem envelopeGenerators_subset_closure (β : ℕ → A) (hβ : ∀ e, e < 2 → β e = 0)
    (hJ : firstGenerator ∈ S) (hB : secondGenerator β ∈ S) : envelopeGenerators β ⊆ S := by
  have h30 : (matrixUnit 3 0 : Operator A) ∈ S := by
    rw [← secondGenerator_mul_mul β, ← firstGenerator_cube]
    exact S.mul_mem hB (S.mul_mem (S.mul_mem hJ (S.mul_mem hJ hJ)) hB)
  have hcol : ∀ i : Fin 4, (matrixUnit i 0 : Operator A) ∈ S := by
    have e2 := firstGenerator_mul_unit (A := A) 3 (by decide)
    have e1 := firstGenerator_mul_unit (A := A) 2 (by decide)
    have e0 := firstGenerator_mul_unit (A := A) 1 (by decide)
    rw [show (3 : Fin 4) - 1 = 2 from rfl] at e2
    rw [show (2 : Fin 4) - 1 = 1 from rfl] at e1
    rw [show (1 : Fin 4) - 1 = 0 from rfl] at e0
    have h20 : (matrixUnit 2 0 : Operator A) ∈ S := e2 ▸ S.mul_mem hJ h30
    have h10 : (matrixUnit 1 0 : Operator A) ∈ S := e1 ▸ S.mul_mem hJ h20
    have h00 : (matrixUnit 0 0 : Operator A) ∈ S := e0 ▸ S.mul_mem hJ h10
    intro i
    fin_cases i
    · exact h00
    · exact h10
    · exact h20
    · exact h30
  have hu : ∀ i j : Fin 4, (matrixUnit i j : Operator A) ∈ S := by
    intro i j
    have e1 := unit_mul_firstGenerator (A := A) i 0 (by decide)
    have e2 := unit_mul_firstGenerator (A := A) i 1 (by decide)
    have e3 := unit_mul_firstGenerator (A := A) i 2 (by decide)
    rw [show (0 : Fin 4) + 1 = 1 from rfl] at e1
    rw [show (1 : Fin 4) + 1 = 2 from rfl] at e2
    rw [show (2 : Fin 4) + 1 = 3 from rfl] at e3
    have h1 : (matrixUnit i 1 : Operator A) ∈ S := e1 ▸ S.mul_mem (hcol i) hJ
    have h2 : (matrixUnit i 2 : Operator A) ∈ S := e2 ▸ S.mul_mem h1 hJ
    have h3 : (matrixUnit i 3 : Operator A) ∈ S := e3 ▸ S.mul_mem h2 hJ
    fin_cases j
    · exact hcol i
    · exact h1
    · exact h2
    · exact h3
  have hC : cornerEntries β ∈ S := by
    have : cornerEntries β = secondGenerator β - matrixUnit 3 0 := by
      exact LinearMap.ext fun v => by simp [secondGenerator]
    rw [this]
    exact S.sub_mem hB h30
  have hcorner : ∀ i j k l : Fin 4, matrixUnit i j * cornerEntries β * matrixUnit k l ∈ S :=
    fun i j k l => S.mul_mem (S.mul_mem (hu _ _) hC) (hu _ _)
  intro G hG
  simp only [envelopeGenerators, Set.mem_insert_iff, Set.mem_singleton_iff] at hG
  rcases hG with rfl | rfl | rfl | rfl
  · rw [translation_one_eq_units, ← corner_translation β]
    exact S.add_mem (S.add_mem (S.add_mem (hu _ _) (hu _ _)) (hu _ _))
      (S.mul_mem (hcorner _ _ _ _) (hu _ _))
  · rw [translation_neg_one_eq_units, ← corner_translation_neg β]
    exact S.add_mem (S.add_mem (S.add_mem (hu _ _) (hu _ _)) (hu _ _))
      (S.mul_mem (hu _ _) (hcorner _ _ _ _))
  · rw [parityProjection_eq_units, ← corner_parity β]
    exact S.add_mem (S.add_mem (hcorner _ _ _ _) (hu _ _)) (hu _ _)
  · rw [dyadicShift_eq_units β hβ, ← corner_shift β]
    exact hcorner _ _ _ _

end Subring

end

end B0187
