module

public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Data.Matrix.Composition

@[expose] public section

namespace B0177

open PowerSeries Finset

universe u

variable {R : Type u} [Ring R]

theorem sum_antidiagonal_double (F : ℕ × ℕ → R)
    (hF : ∀ p : ℕ × ℕ, ¬ (2 ∣ p.1 ∧ 2 ∣ p.2) → F p = 0) (j : ℕ) :
    ∑ p ∈ antidiagonal (2 * j), F p = ∑ q ∈ antidiagonal j, F (2 * q.1, 2 * q.2) := by
  let e : ℕ × ℕ ↪ ℕ × ℕ := ⟨fun q => (2 * q.1, 2 * q.2), by
    intro a b h
    simp only [Prod.mk.injEq] at h
    ext <;> omega⟩
  have hsub : (antidiagonal j).map e ⊆ antidiagonal (2 * j) := by
    intro p hp
    simp only [mem_map, mem_antidiagonal] at hp ⊢
    obtain ⟨q, hq, rfl⟩ := hp
    change 2 * q.1 + 2 * q.2 = 2 * j
    omega
  rw [← Finset.sum_subset hsub, Finset.sum_map]
  · rfl
  · intro p hp hpn
    apply hF
    rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    apply hpn
    simp only [mem_map, mem_antidiagonal] at hp ⊢
    exact ⟨(a, b), by omega, Prod.ext ha.symm hb.symm⟩

noncomputable def doubling : R⟦X⟧ →+* R⟦X⟧ where
  toFun φ := PowerSeries.mk fun k => if 2 ∣ k then coeff (k / 2) φ else 0
  map_one' := by
    ext k
    simp only [coeff_mk, coeff_one]
    split_ifs <;> first | rfl | omega
  map_mul' φ ψ := by
    ext k
    simp only [coeff_mk, coeff_mul]
    split_ifs with hk
    · obtain ⟨j, rfl⟩ := hk
      symm
      refine (sum_antidiagonal_double _ ?_ j).trans ?_
      · intro p hp
        by_cases h1 : 2 ∣ p.1
        · have h2 : ¬ 2 ∣ p.2 := fun h2 => hp ⟨h1, h2⟩
          simp [h2]
        · simp [h1]
      · rw [Nat.mul_div_cancel_left _ (show 0 < 2 by norm_num)]
        refine Finset.sum_congr rfl fun q _ => ?_
        simp [Nat.mul_div_cancel_left _ (show 0 < 2 by norm_num)]
    · symm
      apply Finset.sum_eq_zero
      intro p hp
      rw [mem_antidiagonal] at hp
      by_cases h1 : 2 ∣ p.1
      · have h2 : ¬ 2 ∣ p.2 := fun h2 => hk (hp ▸ dvd_add h1 h2)
        simp [h2]
      · simp [h1]
  map_zero' := by
    ext k
    simp
  map_add' φ ψ := by
    ext k
    simp only [coeff_mk, map_add]
    split_ifs <;> simp

theorem coeff_doubling (φ : R⟦X⟧) (k : ℕ) :
    coeff k (doubling φ) = if 2 ∣ k then coeff (k / 2) φ else 0 := by
  simp [doubling]

theorem doubling_C (a : R) : doubling (C a) = C a := by
  ext k
  rw [coeff_doubling, coeff_C, coeff_C]
  split_ifs <;> first | rfl | omega

noncomputable def toeplitz (L : ℕ) : R⟦X⟧ →+* Matrix (Fin L) (Fin L) R where
  toFun φ := Matrix.of fun i j => if (j : ℕ) ≤ i then coeff ((i : ℕ) - j) φ else 0
  map_one' := by
    ext i j
    simp only [Matrix.of_apply, coeff_one, Matrix.one_apply, Fin.ext_iff]
    split_ifs <;> first | rfl | omega
  map_mul' φ ψ := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply]
    split_ifs with hji
    · rw [coeff_mul]
      symm
      refine Finset.sum_bij_ne_zero (fun k _ _ => ((i : ℕ) - k, (k : ℕ) - j)) ?_ ?_ ?_ ?_
      · intro k _ hk
        rw [mem_antidiagonal]
        by_cases h1 : (k : ℕ) ≤ i
        · by_cases h2 : (j : ℕ) ≤ k
          · omega
          · simp [h2] at hk
        · simp [h1] at hk
      · intro a _ ha b _ hb hab
        simp only [Prod.mk.injEq] at hab
        by_cases h1 : (a : ℕ) ≤ i
        · by_cases h2 : (b : ℕ) ≤ i
          · ext
            omega
          · simp [h2] at hb
        · simp [h1] at ha
      · intro p hp hpz
        rw [mem_antidiagonal] at hp
        have e1 : (i : ℕ) - ((j : ℕ) + p.2) = p.1 := by omega
        have e2 : (j : ℕ) + p.2 - j = p.2 := by omega
        refine ⟨⟨(j : ℕ) + p.2, by omega⟩, Finset.mem_univ _, ?_, Prod.ext e1 e2⟩
        change (if (j : ℕ) + p.2 ≤ i then coeff ((i : ℕ) - ((j : ℕ) + p.2)) φ else 0) *
          (if (j : ℕ) ≤ j + p.2 then coeff ((j : ℕ) + p.2 - j) ψ else 0) ≠ 0
        simp only [show (j : ℕ) + p.2 ≤ i by omega, show (j : ℕ) ≤ j + p.2 by omega, ↓reduceIte,
          e1, e2]
        exact hpz
      · intro k _ hk
        by_cases h1 : (k : ℕ) ≤ i
        · by_cases h2 : (j : ℕ) ≤ k
          · simp [h1, h2]
          · simp [h2] at hk
        · simp [h1] at hk
    · symm
      apply Finset.sum_eq_zero
      intro k _
      by_cases h1 : (k : ℕ) ≤ i
      · have h2 : ¬ (j : ℕ) ≤ k := by omega
        simp [h2]
      · simp [h1]
  map_zero' := by
    ext i j
    simp
  map_add' φ ψ := by
    ext i j
    simp only [Matrix.of_apply, map_add, Matrix.add_apply]
    split_ifs <;> simp

theorem toeplitz_apply (L : ℕ) (φ : R⟦X⟧) (i j : Fin L) :
    toeplitz L φ i j = if (j : ℕ) ≤ i then coeff ((i : ℕ) - j) φ else 0 := rfl

theorem toeplitz_C (L : ℕ) (a : R) (i j : Fin L) :
    toeplitz L (C a) i j = if i = j then a else 0 := by
  rw [toeplitz_apply, coeff_C]
  by_cases h : i = j
  · subst h
    simp
  · have h' : (i : ℕ) ≠ j := fun h' => h (Fin.ext h')
    by_cases hle : (j : ℕ) ≤ i
    · simp [hle, h, show (i : ℕ) - j ≠ 0 by omega]
    · simp [hle, h]

theorem comp_mul {I J K T : Type*} [Fintype J] [Fintype T] (A : Matrix I J (Matrix T T R))
    (B : Matrix J K (Matrix T T R)) :
    Matrix.comp I K T T R (A * B) = Matrix.comp I J T T R A * Matrix.comp J K T T R B := by
  ext ⟨i, i'⟩ ⟨k, k'⟩
  simp [Matrix.comp_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]

end B0177
