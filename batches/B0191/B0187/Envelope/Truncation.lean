module

public import B0187.Envelope.Dyadic

@[expose] public section

namespace B0187

noncomputable section

open Finsupp Statements

universe u

variable {A : Type u} [Ring A]

theorem exists_levelClass (m : ℕ) (y : ℤ) : ∃ j : Fin (2 ^ m), (2 : ℤ) ^ m ∣ 3 * (y - j) + 1 := by
  obtain ⟨a, b, hab⟩ := isCoprime_three_two_pow m
  have hq : (0 : ℤ) < 2 ^ m := by positivity
  have hlt : ((y + a) % 2 ^ m).toNat < 2 ^ m := by
    have h₁ := Int.emod_lt_of_pos (y + a) hq
    have h₂ := Int.emod_nonneg (y + a) hq.ne'
    have h₃ : (((y + a) % 2 ^ m).toNat : ℤ) < ((2 ^ m : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg h₂]
      push_cast
      exact h₁
    exact_mod_cast h₃
  refine ⟨⟨_, hlt⟩, ?_⟩
  rw [dvd_three_mul_iff_dvd_sub hab]
  simp only [sub_zero]
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hq.ne')]
  exact ⟨(y + a) / 2 ^ m, by linarith [Int.mul_ediv_add_emod (y + a) (2 ^ m)]⟩

theorem levelClass_unique {m : ℕ} {y : ℤ} {j j' : Fin (2 ^ m)}
    (h : (2 : ℤ) ^ m ∣ 3 * (y - j) + 1) (h' : (2 : ℤ) ^ m ∣ 3 * (y - j') + 1) : j = j' := by
  have h₃ := dvd_sub h h'
  rw [show 3 * (y - (j : ℤ)) + 1 - (3 * (y - j') + 1) = 3 * ((j' : ℤ) - j) by ring] at h₃
  exact (fin_eq_of_dvd ((isCoprime_three_two_pow m).symm.dvd_of_dvd_mul_left h₃)).symm

theorem unitMap_levelUnit_single (m : ℕ) (Z : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) A) {y : ℤ}
    {j : Fin (2 ^ m)} (hj : (2 : ℤ) ^ m ∣ 3 * (y - j) + 1) (a : A) :
    unitMap (levelUnit m) (scalar : A →+* Operator A) Z (single y a) =
      ∑ i : Fin (2 ^ m), single (y + ((i : ℤ) - j)) (Z i j * a) := by
  simp only [unitMap, LinearMap.sum_apply, mul_apply_eq_comp, scalar_single,
    levelUnit_single]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single j (fun j' _ hj' => ite_eq_right fun h => hj'
    (levelClass_unique h hj)) (fun h => absurd (Finset.mem_univ j) h), ite_eq_left hj]

theorem exists_classRep (m : ℕ) (j : ℤ) : ∃ x : ℤ, (2 : ℤ) ^ m ∣ 3 * (x - j) + 1 := by
  obtain ⟨x, hx⟩ := exists_residue_of_three_mul m j
  exact ⟨x, (hx x).2 (by simp)⟩

def classRep (m : ℕ) (j : ℤ) : ℤ := Classical.choose (exists_classRep m j)

theorem classRep_spec (m : ℕ) (j : ℤ) : (2 : ℤ) ^ m ∣ 3 * (classRep m j - j) + 1 :=
  Classical.choose_spec (exists_classRep m j)

def truncation (m : ℕ) (d : ℤ → ℤ) (c : ℤ → A) : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) A :=
  Matrix.of fun i j => if (i : ℤ) = j + d (classRep m j) then c (classRep m j) else 0

theorem weightedShift_sub_truncation_single (m : ℕ) (d : ℤ → ℤ) (c : ℤ → A) {y : ℤ}
    {j : Fin (2 ^ m)} (hj : (2 : ℤ) ^ m ∣ 3 * (y - j) + 1)
    (hconst : d y = d (classRep m j) ∧ c y = c (classRep m j))
    (hrange : c (classRep m j) = 0 ∨
      (0 ≤ (j : ℤ) + d (classRep m j) ∧ (j : ℤ) + d (classRep m j) < 2 ^ m)) :
    (weightedShift d c - unitMap (levelUnit m) (scalar : A →+* Operator A)
      (truncation m d c)) (single y 1) = 0 := by
  rw [LinearMap.sub_apply, weightedShift_single, unitMap_levelUnit_single m _ hj, hconst.1,
    hconst.2, sub_eq_zero]
  simp only [truncation, Matrix.of_apply, mul_one]
  rcases hrange with h0 | ⟨hlo, hhi⟩
  · rw [h0, single_zero]
    symm
    refine Finset.sum_eq_zero fun i _ => ?_
    split_ifs <;> simp
  · have hlt : ((j : ℤ) + d (classRep m j)).toNat < 2 ^ m := by
      have : (((j : ℤ) + d (classRep m j)).toNat : ℤ) < ((2 ^ m : ℕ) : ℤ) := by
        rw [Int.toNat_of_nonneg hlo]
        push_cast
        exact hhi
      exact_mod_cast this
    set i₀ : Fin (2 ^ m) := ⟨_, hlt⟩
    have hi₀ : ((i₀ : ℕ) : ℤ) = (j : ℤ) + d (classRep m j) := Int.toNat_of_nonneg hlo
    rw [Finset.sum_eq_single i₀]
    · rw [ite_eq_left hi₀, hi₀]
      congr 1
      ring
    · intro i _ hi
      rw [ite_eq_right fun h => hi (Fin.ext (by omega)), single_zero]
    · intro h
      exact absurd (Finset.mem_univ i₀) h

end

end B0187
