module

public import B0187.Envelope.Generators
public import B0187.Rank.MatrixUnits

@[expose] public section

namespace B0187

noncomputable section

open Finsupp Statements

universe u

variable {A : Type u} [Ring A]

def classProjection (m : ℕ) (j : ℤ) : Operator A :=
  diagonal fun y => if (2 : ℤ) ^ m ∣ 3 * (y - j) + 1 then 1 else 0

def levelUnit (m : ℕ) (i j : Fin (2 ^ m)) : Operator A :=
  translation ((i : ℤ) - j) * classProjection m (j : ℤ)

theorem classProjection_mem (S : Subring (Operator A)) (h₁ : translation 1 ∈ S)
    (h₂ : translation (-1) ∈ S) (hE : parityProjection ∈ S) (m : ℕ) (j : ℤ) :
    (classProjection m j : Operator A) ∈ S :=
  diagonal_shift_mem S h₁ h₂ _ (diagonal_zeroClass_mem S h₁ h₂ hE m) j

theorem levelUnit_single (m : ℕ) (i j : Fin (2 ^ m)) (y : ℤ) (a : A) :
    (levelUnit m i j : Operator A) (single y a) =
      if (2 : ℤ) ^ m ∣ 3 * (y - j) + 1 then single (y + ((i : ℤ) - j)) a else 0 := by
  simp only [levelUnit, mul_apply_eq_comp, classProjection, diagonal_single,
    translation_single]
  split_ifs <;> simp

theorem fin_eq_of_dvd {m : ℕ} {i j : Fin (2 ^ m)} (h : (2 : ℤ) ^ m ∣ (i : ℤ) - j) : i = j := by
  have hi := i.isLt
  have hj := j.isLt
  have hlt : |(i : ℤ) - j| < 2 ^ m := by
    rw [abs_lt]
    constructor
    · have : (j : ℤ) < 2 ^ m := by exact_mod_cast hj
      omega
    · have : (i : ℤ) < 2 ^ m := by exact_mod_cast hi
      omega
  have := Int.eq_zero_of_abs_lt_dvd h hlt
  exact Fin.ext (by omega)

theorem levelUnit_mul (m : ℕ) (i j k l : Fin (2 ^ m)) :
    (levelUnit m i j * levelUnit m k l : Operator A) =
      if j = k then levelUnit m i l else 0 := by
  refine Operator.ext_single fun y => ?_
  rw [mul_apply_eq_comp, levelUnit_single m k l]
  by_cases h₁ : (2 : ℤ) ^ m ∣ 3 * (y - l) + 1
  · rw [ite_eq_left h₁, levelUnit_single]
    have key : (2 : ℤ) ^ m ∣ 3 * (y + ((k : ℤ) - l) - j) + 1 ↔ j = k := by
      have h3 : 3 * (y + ((k : ℤ) - l) - j) + 1 = (3 * (y - l) + 1) + 3 * ((k : ℤ) - j) := by
        ring
      rw [h3, dvd_add_right h₁]
      constructor
      · intro h
        exact (fin_eq_of_dvd ((isCoprime_three_two_pow m).symm.dvd_of_dvd_mul_left h)).symm
      · rintro rfl
        simp
    by_cases hjk : j = k
    · rw [ite_eq_left (key.2 hjk), ite_eq_left hjk, levelUnit_single, ite_eq_left h₁]
      subst hjk
      congr 1
      ring
    · rw [ite_eq_right (fun h => hjk (key.1 h)), ite_eq_right hjk, LinearMap.zero_apply]
  · rw [ite_eq_right h₁, map_zero]
    split_ifs
    · rw [levelUnit_single, ite_eq_right h₁]
    · rfl

theorem dvd_three_mul_iff_dvd_sub {m : ℕ} {a b : ℤ} (hab : a * 3 + b * 2 ^ m = 1) (y i : ℤ) :
    (2 : ℤ) ^ m ∣ 3 * (y - i) + 1 ↔ (2 : ℤ) ^ m ∣ (y + a) - i - 0 := by
  have h3 : 3 * (y - i) + 1 = 3 * ((y + a) - i - 0) + b * 2 ^ m := by linear_combination -hab
  rw [h3, dvd_add_left (dvd_mul_left _ _)]
  exact ⟨fun h => (isCoprime_three_two_pow m).symm.dvd_of_dvd_mul_left h,
    fun h => dvd_mul_of_dvd_right h 3⟩

theorem sum_levelUnit_diag (m : ℕ) : ∑ i : Fin (2 ^ m), (levelUnit m i i : Operator A) = 1 := by
  have h : ∀ i : Fin (2 ^ m), (levelUnit m i i : Operator A) =
      diagonal fun y => if (2 : ℤ) ^ m ∣ 3 * (y - i) + 1 then (1 : A) else 0 := by
    intro i
    rw [levelUnit, sub_self, translation_zero, one_mul, classProjection]
  simp only [h]
  rw [← map_sum]
  obtain ⟨a, b, hab⟩ := isCoprime_three_two_pow m
  have h' : (fun y : ℤ => ∑ i : Fin (2 ^ m),
      if (2 : ℤ) ^ m ∣ 3 * (y - i) + 1 then (1 : A) else 0) = 1 := by
    funext y
    rw [Fin.sum_univ_eq_sum_range (fun t => if (2 : ℤ) ^ m ∣ 3 * (y - t) + 1 then (1 : A) else 0)]
    simp only [dvd_three_mul_iff_dvd_sub hab]
    exact sum_residue_indicator m 0 (y + a)
  have h'' : (∑ i : Fin (2 ^ m), fun y : ℤ =>
      if (2 : ℤ) ^ m ∣ 3 * (y - i) + 1 then (1 : A) else 0) =
      fun y => ∑ i : Fin (2 ^ m), if (2 : ℤ) ^ m ∣ 3 * (y - i) + 1 then (1 : A) else 0 := by
    funext y
    simp
  rw [h'', h', map_one]

theorem scalar_mul_levelUnit (m : ℕ) (c : A) (i j : Fin (2 ^ m)) :
    scalar c * levelUnit m i j = levelUnit m i j * scalar c :=
  Operator.ext_single fun y => by
    simp only [mul_apply_eq_comp, levelUnit_single, scalar_single, mul_one]
    split_ifs <;> simp

theorem isMatrixUnitSystem_levelUnit (m : ℕ) :
    IsMatrixUnitSystem (levelUnit m) (scalar : A →+* Operator A) where
  mul_eq := levelUnit_mul m
  sum_diag := sum_levelUnit_diag m
  comm := scalar_mul_levelUnit m

theorem unitMap_levelUnit_zero (a : A) :
    unitMap (levelUnit 0) (scalar : A →+* Operator A) (Matrix.of fun _ _ => a) = scalar a := by
  set z : Fin (2 ^ 0) := ⟨0, by norm_num⟩
  have hu : ∀ i : Fin (2 ^ 0), i = z := fun i => Fin.ext (by
    have := i.isLt
    simp only [pow_zero, Nat.lt_one_iff] at this
    simp [z])
  rw [unitMap, Finset.sum_eq_single z (fun i _ hi => absurd (hu i) hi)
      (fun h => absurd (Finset.mem_univ z) h),
    Finset.sum_eq_single z (fun i _ hi => absurd (hu i) hi)
      (fun h => absurd (Finset.mem_univ z) h)]
  rw [levelUnit, sub_self, translation_zero, one_mul, classProjection]
  have : (fun y : ℤ => if (2 : ℤ) ^ 0 ∣ 3 * (y - ((z : ℕ) : ℤ)) + 1 then (1 : A) else 0) = 1 := by
    funext y
    simp
  rw [this, map_one, one_mul, Matrix.of_apply]

theorem pow_dvd_iff_or (m : ℕ) (t : ℤ) :
    (2 : ℤ) ^ m ∣ t ↔ ((2 : ℤ) ^ (m + 1) ∣ t ∨ (2 : ℤ) ^ (m + 1) ∣ t - 2 ^ m) := by
  constructor
  · rintro ⟨u, rfl⟩
    rcases Int.even_or_odd u with ⟨v, rfl⟩ | ⟨v, rfl⟩
    · exact Or.inl ⟨v, by ring⟩
    · exact Or.inr ⟨v, by ring⟩
  · rintro (⟨u, hu⟩ | ⟨u, hu⟩)
    · exact ⟨2 * u, by rw [hu]; ring⟩
    · exact ⟨2 * u + 1, by linear_combination hu⟩

theorem not_pow_dvd_and (m : ℕ) (t : ℤ) :
    ¬ ((2 : ℤ) ^ (m + 1) ∣ t ∧ (2 : ℤ) ^ (m + 1) ∣ t - 2 ^ m) := by
  rintro ⟨h₁, h₂⟩
  have h₃ := dvd_sub h₁ h₂
  rw [sub_sub_cancel, pow_succ, ← mul_one ((2 : ℤ) ^ m), mul_assoc, one_mul,
    mul_dvd_mul_iff_left (by positivity)] at h₃
  norm_num at h₃

theorem dvd_sub_three_mul_iff (m : ℕ) (t : ℤ) :
    (2 : ℤ) ^ (m + 1) ∣ t - 3 * 2 ^ m ↔ (2 : ℤ) ^ (m + 1) ∣ t - 2 ^ m := by
  have e : t - 3 * 2 ^ m = (t - 2 ^ m) - 2 ^ (m + 1) := by ring
  rw [e]
  constructor
  · intro h
    simpa using dvd_add h (dvd_refl ((2 : ℤ) ^ (m + 1)))
  · intro h
    exact dvd_sub h (dvd_refl _)

def levelEquiv (m : ℕ) : Fin 2 × Fin (2 ^ m) ≃ Fin (2 ^ (m + 1)) :=
  finProdFinEquiv.trans (finCongr (by ring))

theorem levelEquiv_val (m : ℕ) (s : Fin 2) (i : Fin (2 ^ m)) :
    ((levelEquiv m (s, i) : Fin (2 ^ (m + 1))) : ℕ) = i + 2 ^ m * s := rfl

theorem levelUnit_split (m : ℕ) (i j : Fin (2 ^ m)) :
    (levelUnit (m + 1) (levelEquiv m (0, i)) (levelEquiv m (0, j)) +
      levelUnit (m + 1) (levelEquiv m (1, i)) (levelEquiv m (1, j)) : Operator A) =
      levelUnit m i j := by
  refine Operator.ext_single fun y => ?_
  rw [LinearMap.add_apply, levelUnit_single, levelUnit_single, levelUnit_single]
  simp only [levelEquiv_val, Fin.val_zero, Fin.val_one, mul_zero, add_zero, mul_one]
  push_cast
  have hidx : y + ((i : ℤ) + 2 ^ m - ((j : ℤ) + 2 ^ m)) = y + ((i : ℤ) - j) := by ring
  have hsub : 3 * (y - ((j : ℤ) + 2 ^ m)) + 1 = (3 * (y - j) + 1) - 3 * 2 ^ m := by ring
  rw [hidx, hsub]
  simp only [dvd_sub_three_mul_iff]
  have hor := pow_dvd_iff_or m (3 * (y - j) + 1)
  have hand := not_pow_dvd_and m (3 * (y - j) + 1)
  split_ifs <;> simp_all

theorem doubleDiagonal_levelEquiv (m : ℕ) (X : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) A)
    (s t : Fin 2) (i j : Fin (2 ^ m)) :
    doubleDiagonal X (levelEquiv m (s, i)) (levelEquiv m (t, j)) = if s = t then X i j else 0 := by
  have hq : 0 < 2 ^ m := Nat.two_pow_pos m
  have hdiv : ∀ (s : Fin 2) (i : Fin (2 ^ m)), ((i : ℕ) + 2 ^ m * s) / 2 ^ m = s := by
    intro s i
    rw [Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt i.isLt, zero_add]
  have hmod : ∀ (s : Fin 2) (i : Fin (2 ^ m)), ((i : ℕ) + 2 ^ m * s) % 2 ^ m = i := by
    intro s i
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
  simp only [doubleDiagonal, Matrix.of_apply, levelEquiv_val, hdiv, hmod, Fin.val_inj]

theorem unitMap_doubleDiagonal (m : ℕ) (X : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) A) :
    unitMap (levelUnit (m + 1)) (scalar : A →+* Operator A) (doubleDiagonal X) =
      unitMap (levelUnit m) (scalar : A →+* Operator A) X := by
  rw [unitMap, ← (levelEquiv m).sum_comp]
  simp only [← (levelEquiv m).sum_comp (fun j => levelUnit (m + 1) _ j * _),
    Fintype.sum_prod_type, Fin.sum_univ_two, doubleDiagonal_levelEquiv]
  simp only [Fin.zero_eq_one_iff, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ite_true,
    ite_false, map_zero, mul_zero, Finset.sum_const_zero, add_zero, zero_add,
    ← Finset.sum_add_distrib, ← add_mul, levelUnit_split]
  rfl

end

end B0187
