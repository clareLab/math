module

public import B0187.Envelope.Truncation
public import B0187.Rank.Entry

@[expose] public section

namespace B0187

noncomputable section

open Finsupp Statements

universe u

variable {A : Type u} [Ring A]

theorem fin_val_eq_zero_of_dvd {m : ℕ} {j : Fin (2 ^ m)} (h : (2 : ℤ) ^ m ∣ ((j : ℕ) : ℤ)) :
    (j : ℕ) = 0 := by
  have hj := j.isLt
  have hlt : |((j : ℕ) : ℤ)| < 2 ^ m := by
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast hj
  have := Int.eq_zero_of_abs_lt_dvd h hlt
  omega

theorem twoAdicValuation_lt_of_class {m : ℕ} {x : ℤ} {j : Fin (2 ^ m)}
    (hx : (2 : ℤ) ^ m ∣ 3 * (x - j) + 1) (hj : (j : ℕ) ≠ 0) : twoAdicValuation x < m := by
  by_contra hle
  push Not at hle
  have h₁ := (pow_dvd_iff_le_twoAdicValuation m x).2 hle
  have h₂ := dvd_sub h₁ hx
  rw [show 3 * x + 1 - (3 * (x - j) + 1) = 3 * ((j : ℕ) : ℤ) by ring] at h₂
  exact hj (fin_val_eq_zero_of_dvd ((isCoprime_three_two_pow m).symm.dvd_of_dvd_mul_left h₂))

theorem twoAdicValuation_eq_of_class {m : ℕ} {x x' : ℤ} {j : Fin (2 ^ m)}
    (hx : (2 : ℤ) ^ m ∣ 3 * (x - j) + 1) (hx' : (2 : ℤ) ^ m ∣ 3 * (x' - j) + 1)
    (hj : (j : ℕ) ≠ 0) : twoAdicValuation x' = twoAdicValuation x := by
  apply twoAdicValuation_eq_of_dvd
  have hv := twoAdicValuation_lt_of_class hx hj
  have h₂ := dvd_sub hx' hx
  rw [show 3 * (x' - j) + 1 - (3 * (x - j) + 1) = 3 * (x' - x) by ring] at h₂
  exact (pow_dvd_pow 2 hv).trans ((isCoprime_three_two_pow m).symm.dvd_of_dvd_mul_left h₂)

theorem class_dvd_sub {m : ℕ} {x x' : ℤ} {j : Fin (2 ^ m)}
    (hx : (2 : ℤ) ^ m ∣ 3 * (x - j) + 1) (hx' : (2 : ℤ) ^ m ∣ 3 * (x' - j) + 1) :
    (2 : ℤ) ^ m ∣ x' - x := by
  have h₂ := dvd_sub hx' hx
  rw [show 3 * (x' - j) + 1 - (3 * (x - j) + 1) = 3 * (x' - x) by ring] at h₂
  exact (isCoprime_three_two_pow m).symm.dvd_of_dvd_mul_left h₂

theorem twoAdicValuation_add_two_le_of_class {m : ℕ} {x : ℤ} {j : Fin (2 ^ m)}
    (hx : (2 : ℤ) ^ m ∣ 3 * (x - j) + 1) (hj : (j : ℕ) ≠ 0) (hj' : (j : ℕ) ≠ 2 ^ (m - 1)) :
    twoAdicValuation x + 2 ≤ m := by
  have hv := twoAdicValuation_lt_of_class hx hj
  by_contra hle
  have hm : m - 1 + 1 = m := by omega
  have hv' : twoAdicValuation x = m - 1 := by omega
  have h₁ := (twoAdicValuation_eq_iff (m - 1) x).1 hv'
  rw [hm] at h₁
  have e : 3 * ((j : ℕ) : ℤ) = (3 * x + 1) - (3 * (x - j) + 1) := by ring
  have hd₁ : (2 : ℤ) ^ (m - 1) ∣ ((j : ℕ) : ℤ) :=
    (isCoprime_three_two_pow _).symm.dvd_of_dvd_mul_left (by
      rw [e]
      exact dvd_sub h₁.1 ((pow_dvd_pow 2 (Nat.sub_le m 1)).trans hx))
  have hd₂ : ¬ (2 : ℤ) ^ m ∣ ((j : ℕ) : ℤ) := fun h => h₁.2 (by
    have e' : 3 * x + 1 = 3 * ((j : ℕ) : ℤ) + (3 * (x - j) + 1) := by ring
    rw [e']
    exact dvd_add (dvd_mul_of_dvd_right h 3) hx)
  obtain ⟨k, hk⟩ := hd₁
  have hP : (0 : ℤ) < 2 ^ (m - 1) := by positivity
  have hpow : (2 : ℤ) ^ m = 2 * 2 ^ (m - 1) := by
    rw [← pow_succ', hm]
  have hjlt : ((j : ℕ) : ℤ) < 2 ^ m := by exact_mod_cast j.isLt
  have hjpos : (0 : ℤ) < ((j : ℕ) : ℤ) := by
    have := Nat.pos_of_ne_zero hj
    exact_mod_cast this
  rw [hk] at hjlt hjpos
  have hk₁ : 0 < k := pos_of_mul_pos_right hjpos hP.le
  have hk₂ : k < 2 := by
    rw [hpow] at hjlt
    exact lt_of_mul_lt_mul_left (by linarith) hP.le
  have hk₃ : k = 1 := by omega
  apply hj'
  have : ((j : ℕ) : ℤ) = 2 ^ (m - 1) := by rw [hk, hk₃, mul_one]
  exact_mod_cast this

theorem shift_target_lt {m v : ℕ} {x : ℤ} {j : Fin (2 ^ m)}
    (hx : (2 : ℤ) ^ m ∣ 3 * (x - j) + 1) (hs : IsShiftClass v x) (hv : v + 2 ≤ m) :
    0 ≤ ((j : ℕ) : ℤ) + 2 ^ (v + 1) ∧ ((j : ℕ) : ℤ) + 2 ^ (v + 1) < 2 ^ m := by
  have hw : (0 : ℤ) < 2 ^ v := by positivity
  have hj0 : (0 : ℤ) ≤ ((j : ℕ) : ℤ) := by positivity
  refine ⟨by positivity, ?_⟩
  have h₁ : (2 : ℤ) ^ (v + 2) ∣ 3 * (x - j) + 1 := (pow_dvd_pow 2 hv).trans hx
  have h₂ := dvd_sub hs h₁
  rw [show 3 * (x - 2 ^ v) + 1 - (3 * (x - j) + 1) = 3 * (((j : ℕ) : ℤ) - 2 ^ v) by ring]
    at h₂
  obtain ⟨k, hk⟩ := (isCoprime_three_two_pow _).symm.dvd_of_dvd_mul_left h₂
  obtain ⟨R, hR⟩ : (2 : ℤ) ^ (v + 2) ∣ 2 ^ m := pow_dvd_pow 2 hv
  have e₁ : (2 : ℤ) ^ (v + 2) = 4 * 2 ^ v := by ring
  have e₂ : (2 : ℤ) ^ (v + 1) = 2 * 2 ^ v := by ring
  have hjlt : ((j : ℕ) : ℤ) < 2 ^ m := by exact_mod_cast j.isLt
  rw [e₁] at hk hR
  rw [e₂, hR]
  rw [hR] at hjlt
  have hj : ((j : ℕ) : ℤ) = 2 ^ v * (1 + 4 * k) := by linarith
  rw [hj] at hjlt hj0
  have hk₀ : 0 ≤ 1 + 4 * k := nonneg_of_mul_nonneg_right hj0 hw
  have hlt : 1 + 4 * k < 4 * R := by
    have : 2 ^ v * (1 + 4 * k) < 2 ^ v * (4 * R) := by linarith
    exact lt_of_mul_lt_mul_left this hw.le
  have hle : 3 + 4 * k < 4 * R := by omega
  have : 2 ^ v * (3 + 4 * k) < 2 ^ v * (4 * R) := mul_lt_mul_of_pos_left hle hw
  rw [hj]
  linarith

theorem eq_mul_sum_levelUnit (m : ℕ) (F : Operator A) (bad : Finset (Fin (2 ^ m)))
    (h : ∀ y (j : Fin (2 ^ m)), (2 : ℤ) ^ m ∣ 3 * (y - j) + 1 → j ∉ bad → F (single y 1) = 0) :
    F = F * ∑ j ∈ bad, levelUnit m j j := by
  refine Operator.ext_single fun y => ?_
  obtain ⟨j, hj⟩ := exists_levelClass m y
  rw [mul_apply_eq_comp, LinearMap.sum_apply]
  simp only [levelUnit_single, sub_self, add_zero]
  by_cases hb : j ∈ bad
  · rw [Finset.sum_eq_single j (fun j' _ hj' => ite_eq_right fun h' => hj'
      (levelClass_unique h' hj)) (fun h' => absurd hb h'), ite_eq_left hj]
  · rw [h y j hj hb, Finset.sum_eq_zero (fun j' hj' => ite_eq_right fun h' => hb
      ((levelClass_unique h' hj) ▸ hj')), map_zero]

def generatorFamily (β : ℕ → A) : Fin 4 → Operator A :=
  ![translation 1, translation (-1), parityProjection, dyadicShift β]

def truncationFamily (β : ℕ → A) (m : ℕ) : Fin 4 → Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) A :=
  ![truncation m (fun _ => 1) 1, truncation m (fun _ => -1) 1,
    truncation m 0 fun y => if Even (twoAdicValuation y) then 1 else 0,
    truncation m (fun y => 2 ^ (twoAdicValuation y + 1))
      (fun y => if IsShiftClass (twoAdicValuation y) y then β (twoAdicValuation y) else 0)]

theorem mem_envelopeGenerators_iff (β : ℕ → A) (G : Operator A) :
    G ∈ envelopeGenerators β ↔ ∃ i, generatorFamily β i = G := by
  constructor
  · intro hG
    simp only [envelopeGenerators, Set.mem_insert_iff, Set.mem_singleton_iff] at hG
    rcases hG with rfl | rfl | rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp [generatorFamily, envelopeGenerators]

theorem truncationFamily_spec (β : ℕ → A) {m : ℕ} (hm : 1 ≤ m) (i : Fin 4) :
    ∃ bad : Finset (Fin (2 ^ m)), bad.card ≤ 2 ∧
      ∀ y (j : Fin (2 ^ m)), (2 : ℤ) ^ m ∣ 3 * (y - j) + 1 → j ∉ bad →
        (generatorFamily β i - unitMap (levelUnit m) (scalar : A →+* Operator A)
          (truncationFamily β m i)) (single y 1) = 0 := by
  have hq : 0 < 2 ^ m := Nat.two_pow_pos m
  have hhalf : 2 ^ (m - 1) < 2 ^ m := Nat.pow_lt_pow_right (by norm_num) (by omega)
  let zeroF : Fin (2 ^ m) := ⟨0, hq⟩
  let lastF : Fin (2 ^ m) := ⟨2 ^ m - 1, by omega⟩
  let halfF : Fin (2 ^ m) := ⟨2 ^ (m - 1), hhalf⟩
  fin_cases i
  · refine ⟨{lastF}, by simp, fun y j hy hj => ?_⟩
    change ((translation 1 : Operator A) - unitMap (levelUnit m) (scalar : A →+* Operator A)
      (truncation m (fun _ => 1) 1)) (single y 1) = 0
    have hj' : (j : ℕ) ≠ 2 ^ m - 1 := fun h => hj (Finset.mem_singleton.2 (Fin.ext h))
    have hlt : (j : ℕ) + 1 < 2 ^ m := by have := j.isLt; omega
    refine weightedShift_sub_truncation_single m _ _ hy ⟨rfl, rfl⟩ (Or.inr ⟨by positivity, ?_⟩)
    exact_mod_cast hlt
  · refine ⟨{zeroF}, by simp, fun y j hy hj => ?_⟩
    change ((translation (-1) : Operator A) - unitMap (levelUnit m) (scalar : A →+* Operator A)
      (truncation m (fun _ => -1) 1)) (single y 1) = 0
    have hj' : (j : ℕ) ≠ 0 := fun h => hj (Finset.mem_singleton.2 (Fin.ext h))
    have hlt : (j : ℕ) < 2 ^ m := j.isLt
    refine weightedShift_sub_truncation_single m _ _ hy ⟨rfl, rfl⟩ (Or.inr ⟨?_, ?_⟩)
    · have : 1 ≤ (j : ℕ) := Nat.one_le_iff_ne_zero.2 hj'
      have : (1 : ℤ) ≤ ((j : ℕ) : ℤ) := by exact_mod_cast this
      linarith
    · have : ((j : ℕ) : ℤ) < 2 ^ m := by exact_mod_cast hlt
      linarith
  · refine ⟨{zeroF}, by simp, fun y j hy hj => ?_⟩
    change ((parityProjection : Operator A) - unitMap (levelUnit m) (scalar : A →+* Operator A)
      (truncation m 0 fun y => if Even (twoAdicValuation y) then 1 else 0)) (single y 1) = 0
    have hj' : (j : ℕ) ≠ 0 := fun h => hj (Finset.mem_singleton.2 (Fin.ext h))
    have hv := twoAdicValuation_eq_of_class (classRep_spec m ((j : ℕ) : ℤ)) hy hj'
    refine weightedShift_sub_truncation_single m _ _ hy ⟨rfl, by simp only [hv]⟩
      (Or.inr ⟨by simp, ?_⟩)
    have : ((j : ℕ) : ℤ) < 2 ^ m := by exact_mod_cast j.isLt
    simpa using this
  · refine ⟨{zeroF, halfF}, Finset.card_le_two, fun y j hy hj => ?_⟩
    change (dyadicShift β - unitMap (levelUnit m) (scalar : A →+* Operator A)
      (truncation m (fun y => 2 ^ (twoAdicValuation y + 1))
        (fun y => if IsShiftClass (twoAdicValuation y) y then β (twoAdicValuation y) else 0)))
      (single y 1) = 0
    have hj₀ : (j : ℕ) ≠ 0 := fun h => hj (by simp [Fin.ext_iff, zeroF, h])
    have hj₁ : (j : ℕ) ≠ 2 ^ (m - 1) := fun h => hj (by simp [Fin.ext_iff, halfF, h])
    have hrep := classRep_spec m ((j : ℕ) : ℤ)
    have hv := twoAdicValuation_eq_of_class hrep hy hj₀
    have hv₂ := twoAdicValuation_add_two_le_of_class hrep hj₀ hj₁
    have hsrc : IsShiftClass (twoAdicValuation (classRep m ((j : ℕ) : ℤ))) y ↔
        IsShiftClass (twoAdicValuation (classRep m ((j : ℕ) : ℤ))) (classRep m ((j : ℕ) : ℤ)) :=
      isShiftClass_iff_of_dvd ((pow_dvd_pow 2 hv₂).trans (class_dvd_sub hrep hy))
    refine weightedShift_sub_truncation_single m _ _ hy ⟨by simp only [hv], by simp only [hv, hsrc]⟩
      ?_
    by_cases hs : IsShiftClass (twoAdicValuation (classRep m ((j : ℕ) : ℤ)))
      (classRep m ((j : ℕ) : ℤ))
    · exact Or.inr (shift_target_lt hrep hs hv₂)
    · exact Or.inl (by simp only [hs, ite_false])

theorem exists_truncation_generator (β : ℕ → A) {m : ℕ} (hm : 1 ≤ m) {G : Operator A}
    (hG : G ∈ envelopeGenerators β) :
    ∃ (X : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) A) (bad : Finset (Fin (2 ^ m))), bad.card ≤ 2 ∧
      ∀ y (j : Fin (2 ^ m)), (2 : ℤ) ^ m ∣ 3 * (y - j) + 1 → j ∉ bad →
        (G - unitMap (levelUnit m) (scalar : A →+* Operator A) X) (single y 1) = 0 := by
  obtain ⟨i, rfl⟩ := (mem_envelopeGenerators_iff β G).1 hG
  obtain ⟨bad, hcard, h⟩ := truncationFamily_spec β hm i
  exact ⟨truncationFamily β m i, bad, hcard, h⟩

end

end B0187
