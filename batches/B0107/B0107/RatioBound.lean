module

public import B0107.Basic.Values
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

namespace B0107

open Finset

def signCharacter (a : ZMod 2) : ℝ := if a = 0 then 1 else -1

theorem signCharacter_add (a b : ZMod 2) :
    signCharacter (a + b) = signCharacter a * signCharacter b := by
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rcases zmod_two_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one b with rfl | rfl <;> simp [signCharacter, h11, h10]

theorem signCharacter_sum {ι : Type*} (s : Finset ι) (a : ι → ZMod 2) :
    signCharacter (∑ j ∈ s, a j) = ∏ j ∈ s, signCharacter (a j) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp [signCharacter]
  · intro j s hj ih
    rw [sum_insert hj, prod_insert hj, signCharacter_add, ih]

theorem sum_zmod_two (f : ZMod 2 → ℝ) : ∑ c, f c = f 0 + f 1 := by
  rw [show (univ : Finset (ZMod 2)) = {0, 1} by decide, sum_pair (by decide)]

theorem sum_signCharacter_mul (a : ZMod 2) :
    ∑ c, signCharacter (c * a) = if a = 0 then 2 else 0 := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rw [sum_zmod_two]
  rcases zmod_two_eq_zero_or_one a with rfl | rfl <;> norm_num [signCharacter, h10]

variable {ι : Type*}

theorem eq_add_of_add_add_eq_zero {z w g : ι → ZMod 2} (h : z + w + g = 0) : w = z + g := by
  have key : ∀ a b c : ZMod 2, a + b + c = 0 → b = a + c := by decide
  funext j
  exact key _ _ _ (by simpa only [Pi.add_apply, Pi.zero_apply] using congrFun h j)

theorem pi_zmod_two_add_eq_zero_iff (z w : ι → ZMod 2) : z + w = 0 ↔ z = w := by
  have key : ∀ a b : ZMod 2, a + b = 0 ↔ a = b := by decide
  constructor
  · intro h
    funext j
    exact (key _ _).1 (by simpa only [Pi.add_apply, Pi.zero_apply] using congrFun h j)
  · rintro rfl
    funext j
    exact (key _ _).2 rfl

variable [Fintype ι]

def pairing (ℓ g : ι → ZMod 2) : ZMod 2 := ∑ j, ℓ j * g j

def character (ℓ g : ι → ZMod 2) : ℝ := signCharacter (pairing ℓ g)

theorem character_add (ℓ g h : ι → ZMod 2) :
    character ℓ (g + h) = character ℓ g * character ℓ h := by
  simp only [character, pairing, Pi.add_apply, mul_add, sum_add_distrib, signCharacter_add]

theorem character_zero_left (g : ι → ZMod 2) : character 0 g = 1 := by
  simp [character, pairing, signCharacter]

theorem character_zero_right (ℓ : ι → ZMod 2) : character ℓ 0 = 1 := by
  simp [character, pairing, signCharacter]

theorem sum_character [DecidableEq ι] (u : ι → ZMod 2) :
    ∑ ℓ, character ℓ u = if u = 0 then 2 ^ Fintype.card ι else 0 := by
  simp only [character, pairing, signCharacter_sum]
  rw [← Fintype.prod_sum (fun j c => signCharacter (c * u j))]
  simp only [sum_signCharacter_mul]
  by_cases hu : u = 0
  · simp [hu]
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 hu
    simp only [hu, ↓reduceIte]
    have hj' : u j ≠ 0 := hj
    exact prod_eq_zero (mem_univ j) (by simp [hj'])

theorem sum_sq_mul_character [DecidableEq ι] (I : Finset (ι → ZMod 2)) (g : ι → ZMod 2) :
    ∑ ℓ, (∑ z ∈ I, character ℓ z) ^ 2 * character ℓ g =
      2 ^ Fintype.card ι * ∑ z ∈ I, ∑ w ∈ I, if z + w + g = 0 then (1 : ℝ) else 0 := by
  have h : ∀ ℓ, (∑ z ∈ I, character ℓ z) ^ 2 * character ℓ g =
      ∑ z ∈ I, ∑ w ∈ I, character ℓ (z + w + g) := by
    intro ℓ
    rw [sq, sum_mul_sum, sum_mul]
    refine sum_congr rfl fun z _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun w _ => ?_
    rw [character_add, character_add]
  simp only [h]
  rw [sum_comm]
  simp only [mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  rw [sum_character]
  split_ifs <;> simp

theorem card_mul_le_of_independent [DecidableEq ι] {T : Type*} [Fintype T] (g : T → ι → ZMod 2)
    (c : ℝ) (hc : 0 ≤ c) (hspectrum : ∀ ℓ, ℓ ≠ 0 → -c ≤ ∑ τ, character ℓ (g τ))
    (I : Finset (ι → ZMod 2)) (hI : ∀ z ∈ I, ∀ τ, z + g τ ∉ I) :
    (I.card : ℝ) * (Fintype.card T + c) ≤ c * 2 ^ Fintype.card ι := by
  set N : ℝ := 2 ^ Fintype.card ι with hN
  set F : (ι → ZMod 2) → ℝ := fun ℓ => ∑ z ∈ I, character ℓ z with hF
  have hstep : ∀ τ, ∑ ℓ, F ℓ ^ 2 * character ℓ (g τ) = 0 := by
    intro τ
    simp only [hF]
    rw [sum_sq_mul_character]
    have hne : ∀ z ∈ I, ∀ w ∈ I, ¬ (z + w + g τ = 0) := by
      intro z hz w hw h
      apply hI z hz τ
      rw [← eq_add_of_add_add_eq_zero h]
      exact hw
    have hz0 : ∑ z ∈ I, ∑ w ∈ I, (if z + w + g τ = 0 then (1 : ℝ) else 0) = 0 :=
      sum_eq_zero fun z hz => sum_eq_zero fun w hw => by simp [hne z hz w hw]
    rw [hz0, mul_zero]
  have hzero : ∑ ℓ, F ℓ ^ 2 = N * I.card := by
    have h := sum_sq_mul_character I 0
    simp only [character_zero_right, mul_one, add_zero, pi_zmod_two_add_eq_zero_iff] at h
    simp only [hF]
    rw [h, hN]
    congr 1
    rw [card_eq_sum_ones]
    push_cast
    refine sum_congr rfl fun z hz => ?_
    simp [hz]
  have hF0 : F 0 = I.card := by simp [hF, character_zero_left]
  have htotal : ∑ ℓ, F ℓ ^ 2 * ∑ τ, character ℓ (g τ) = 0 := by
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_eq_zero fun τ _ => hstep τ
  rw [← add_sum_erase _ _ (mem_univ (0 : ι → ZMod 2))] at htotal hzero
  have hlow : (∑ ℓ ∈ univ.erase 0, F ℓ ^ 2) * (-c) ≤
      ∑ ℓ ∈ univ.erase 0, F ℓ ^ 2 * ∑ τ, character ℓ (g τ) := by
    rw [sum_mul]
    exact sum_le_sum fun ℓ hℓ =>
      mul_le_mul_of_nonneg_left (hspectrum ℓ (ne_of_mem_erase hℓ)) (sq_nonneg _)
  simp only [character_zero_left, sum_const, card_univ, nsmul_eq_mul, mul_one, hF0] at htotal
  rw [hF0] at hzero
  set Y := ∑ ℓ ∈ univ.erase 0, F ℓ ^ 2
  set X := ∑ ℓ ∈ univ.erase 0, F ℓ ^ 2 * ∑ τ, character ℓ (g τ)
  have hY : c * Y = c * (N * I.card) - c * (I.card : ℝ) ^ 2 := by
    rw [← hzero]
    ring
  have key : (I.card : ℝ) * ((I.card : ℝ) * (Fintype.card T + c) - c * N) ≤ 0 := by
    nlinarith [hY, hlow, htotal]
  have hN0 : 0 ≤ N := by
    rw [hN]
    positivity
  rcases (Nat.cast_nonneg I.card : (0 : ℝ) ≤ I.card).eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul]
    exact mul_nonneg hc hN0
  · exact not_lt.1 fun hcon => by
      have := mul_pos hpos (sub_pos.2 hcon)
      linarith

end B0107
