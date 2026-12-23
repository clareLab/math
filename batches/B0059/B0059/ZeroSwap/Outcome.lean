module

public import B0059.ZeroSwap.Operators
public import B0059.ZeroSwap.SimpAttr
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace B0059

open Matrix Statements

noncomputable section

theorem zmod2_add_add_self (a b : ZMod 2) : a + b + b = a := by
  revert a b
  decide

theorem zmod2_add_add_self' (a b : ZMod 2) : a + b + a = b := by
  revert a b
  decide

theorem zmod2_eq_add_of_add_eq {a b c : ZMod 2} (h : a + b = c) : a = c + b := by
  rw [← h, zmod2_add_add_self]

theorem stdAddChar_two_mul_self (c : ZMod 2) :
    (ZMod.stdAddChar c : ℂ) * ZMod.stdAddChar c = 1 := by
  rw [← AddChar.map_add_eq_mul, CharTwo.add_self_eq_zero, AddChar.map_zero_eq_one]

theorem inv_sqrt_two_mul_self :
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num), Complex.ofReal_inv,
    Complex.ofReal_ofNat, one_div]

variable {d : ℕ} [NeZero d]

def kSol (xA xB : Fin (d + 1)) (ρ : Outcome d) : ZMod d :=
  if xA = 0 ∧ xB ≠ 0 then msg xB - ρ.2.2.2.1.1.1
  else if xA ≠ 0 ∧ xB = 0 then msg xA - ρ.2.2.1.1 else -ρ.2.2.1.1

def uSol (xA xB : Fin (d + 1)) (ρ : Outcome d) : Res d :=
  (ρ.1 + flag xA, ρ.2.1 + flag xB, kSol xA xB ρ)

attribute [zeroSwap_simps] krausA krausB round1 round2 round3 round4 round5 round6 encodeFlag
  parityA xorCopyA loadMsgA bellMeasureA pauliCorrectA retrieveMsgA hadamardErase phaseFixA
  swapFlagA xorCopyB parityB loadMsgB bellMeasureB pauliCorrectB retrieveMsgB phaseFixB swapFlagB
  resAnc zeroAnc uSol kSol zeroSwap bellAmp hadAmp ColumnMonomial.comp_tgt ColumnMonomial.comp_amp
  encodeFlagMap_input encodeFlagMap_decode flag_zero msg_zero CharTwo.add_self_eq_zero
  zmod2_add_add_self zmod2_add_add_self' zmod2_one_ne_zero zmod2_zero_ne_one id_eq add_zero
  sub_add_cancel neg_add_cancel ne_eq not_true_eq_false not_false_eq_true and_self and_true
  true_and and_false false_and ite_true ite_false mul_one one_mul mul_zero zero_mul
  AddChar.map_zero_eq_one

theorem round1_amp (r1 : ZMod 2) (xA : Fin (d + 1)) (u1 u2 : ZMod 2) (k : ZMod d) :
    (round1 r1).amp (xA, resAnc (u1, u2, k)) = if u1 + flag xA = r1 then 1 else 0 := by
  simp only [zeroSwap_simps]

theorem round2_amp (r1 r2 : ZMod 2) (xB : Fin (d + 1)) (u1 u2 : ZMod 2) (k : ZMod d) :
    (round2 r1 r2).amp (xB, resAnc (u1, u2, k)) = if u2 + flag xB = r2 then 1 else 0 := by
  simp only [zeroSwap_simps]

theorem outcome_case00 (ρ : Outcome d) :
    (krausA ρ).tgt (0, resAnc (uSol 0 0 ρ)) = ((zeroSwap d (0, 0)).1, zeroAnc d) ∧
      (krausB ρ).tgt (0, resAnc (uSol 0 0 ρ)) = ((zeroSwap d (0, 0)).2, zeroAnc d) ∧
      (krausA ρ).amp (0, resAnc (uSol 0 0 ρ)) * (krausB ρ).amp (0, resAnc (uSol 0 0 ρ)) =
        (((Real.sqrt d)⁻¹ : ℝ) : ℂ) * (d : ℂ)⁻¹ * (1 / 2) := by
  obtain ⟨r1, r2, x, ⟨y, c'⟩, c⟩ := ρ
  have h1 := stdAddChar_neg_mul (x.2 * -x.1)
  have h3 := inv_sqrt_two_mul_self
  simp only [zeroSwap_simps]
  set s2 : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  set sd : ℂ := (((Real.sqrt d)⁻¹ : ℝ) : ℂ)
  linear_combination (sd * (d : ℂ)⁻¹ * (s2 * s2)) * h1 + (sd * (d : ℂ)⁻¹) * h3

theorem outcome_case01 (ρ : Outcome d) (xB : Fin (d + 1)) (hB : xB ≠ 0) :
    (krausA ρ).tgt (0, resAnc (uSol 0 xB ρ)) = ((zeroSwap d (0, xB)).1, zeroAnc d) ∧
      (krausB ρ).tgt (xB, resAnc (uSol 0 xB ρ)) = ((zeroSwap d (0, xB)).2, zeroAnc d) ∧
      (krausA ρ).amp (0, resAnc (uSol 0 xB ρ)) * (krausB ρ).amp (xB, resAnc (uSol 0 xB ρ)) =
        (((Real.sqrt d)⁻¹ : ℝ) : ℂ) * (d : ℂ)⁻¹ * (1 / 2) := by
  obtain ⟨r1, r2, x, ⟨y, c'⟩, c⟩ := ρ
  have hfB : flag xB = 1 := flag_of_ne hB
  have huB : unmsg (msg xB) = xB := unmsg_msg xB hB
  have h1 := stdAddChar_neg_mul (y.2 * (msg xB - y.1))
  have h2 := stdAddChar_two_mul_self c'
  have h3 := inv_sqrt_two_mul_self
  simp only [zeroSwap_simps, hB, hfB, huB]
  set s2 : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  set sd : ℂ := (((Real.sqrt d)⁻¹ : ℝ) : ℂ)
  set C' : ℂ := ZMod.stdAddChar c'
  linear_combination (sd * (d : ℂ)⁻¹ * (s2 * s2) * (C' * C')) * h1 +
    (sd * (d : ℂ)⁻¹ * (s2 * s2)) * h2 + (sd * (d : ℂ)⁻¹) * h3

theorem outcome_case10 (ρ : Outcome d) (xA : Fin (d + 1)) (hA : xA ≠ 0) :
    (krausA ρ).tgt (xA, resAnc (uSol xA 0 ρ)) = ((zeroSwap d (xA, 0)).1, zeroAnc d) ∧
      (krausB ρ).tgt (0, resAnc (uSol xA 0 ρ)) = ((zeroSwap d (xA, 0)).2, zeroAnc d) ∧
      (krausA ρ).amp (xA, resAnc (uSol xA 0 ρ)) * (krausB ρ).amp (0, resAnc (uSol xA 0 ρ)) =
        (((Real.sqrt d)⁻¹ : ℝ) : ℂ) * (d : ℂ)⁻¹ * (1 / 2) := by
  obtain ⟨r1, r2, x, ⟨y, c'⟩, c⟩ := ρ
  have hfA : flag xA = 1 := flag_of_ne hA
  have huA : unmsg (msg xA) = xA := unmsg_msg xA hA
  have h1 := stdAddChar_neg_mul (x.2 * (msg xA - x.1))
  have h2 := stdAddChar_two_mul_self c
  have h3 := inv_sqrt_two_mul_self
  simp only [zeroSwap_simps, hA, hfA, huA]
  set s2 : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  set sd : ℂ := (((Real.sqrt d)⁻¹ : ℝ) : ℂ)
  set C : ℂ := ZMod.stdAddChar c
  linear_combination (sd * (d : ℂ)⁻¹ * (s2 * s2) * (C * C)) * h1 +
    (sd * (d : ℂ)⁻¹ * (s2 * s2)) * h2 + (sd * (d : ℂ)⁻¹) * h3

theorem outcome_case11 (ρ : Outcome d) (xA xB : Fin (d + 1)) (hA : xA ≠ 0) (hB : xB ≠ 0) :
    (krausA ρ).tgt (xA, resAnc (uSol xA xB ρ)) = ((zeroSwap d (xA, xB)).1, zeroAnc d) ∧
      (krausB ρ).tgt (xB, resAnc (uSol xA xB ρ)) = ((zeroSwap d (xA, xB)).2, zeroAnc d) ∧
      (krausA ρ).amp (xA, resAnc (uSol xA xB ρ)) * (krausB ρ).amp (xB, resAnc (uSol xA xB ρ)) =
        (((Real.sqrt d)⁻¹ : ℝ) : ℂ) * (d : ℂ)⁻¹ * (1 / 2) := by
  obtain ⟨r1, r2, x, ⟨y, c'⟩, c⟩ := ρ
  have hfA : flag xA = 1 := flag_of_ne hA
  have hfB : flag xB = 1 := flag_of_ne hB
  have huA : unmsg (msg xA) = xA := unmsg_msg xA hA
  have huB : unmsg (msg xB) = xB := unmsg_msg xB hB
  have h1 := stdAddChar_neg_mul (x.2 * -x.1)
  have h2 := stdAddChar_two_mul_self c
  have h2' := stdAddChar_two_mul_self c'
  have h3 := inv_sqrt_two_mul_self
  simp only [zeroSwap_simps, hA, hB, hfA, hfB, huA, huB]
  set s2 : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  set sd : ℂ := (((Real.sqrt d)⁻¹ : ℝ) : ℂ)
  set C : ℂ := ZMod.stdAddChar c
  set C' : ℂ := ZMod.stdAddChar c'
  linear_combination (sd * (d : ℂ)⁻¹ * (s2 * s2) * (C * C) * (C' * C')) * h1 +
    (sd * (d : ℂ)⁻¹ * (s2 * s2) * (C * C)) * h2' + (sd * (d : ℂ)⁻¹ * (s2 * s2)) * h2 +
    (sd * (d : ℂ)⁻¹) * h3

theorem outcome_sol (ρ : Outcome d) (xA xB : Fin (d + 1)) :
    (krausA ρ).tgt (xA, resAnc (uSol xA xB ρ)) = ((zeroSwap d (xA, xB)).1, zeroAnc d) ∧
      (krausB ρ).tgt (xB, resAnc (uSol xA xB ρ)) = ((zeroSwap d (xA, xB)).2, zeroAnc d) ∧
      (krausA ρ).amp (xA, resAnc (uSol xA xB ρ)) * (krausB ρ).amp (xB, resAnc (uSol xA xB ρ)) =
        (((Real.sqrt d)⁻¹ : ℝ) : ℂ) * (d : ℂ)⁻¹ * (1 / 2) := by
  by_cases hA : xA = 0 <;> by_cases hB : xB = 0
  · subst hA hB
    exact outcome_case00 ρ
  · subst hA
    exact outcome_case01 ρ xB hB
  · subst hB
    exact outcome_case10 ρ xA hA
  · exact outcome_case11 ρ xA xB hA hB

theorem amp_eq_zero_of_ne_kSol_00 (ρ : Outcome d) (k : ZMod d) (hk : k ≠ kSol 0 0 ρ) :
    (krausA ρ).amp (0, resAnc (ρ.1 + flag (0 : Fin (d + 1)), ρ.2.1 + flag (0 : Fin (d + 1)), k)) =
      0 := by
  obtain ⟨r1, r2, x, ⟨y, c'⟩, c⟩ := ρ
  have e : kSol 0 0 (r1, r2, x, (y, c'), c) = -x.1 := by simp [kSol]
  have hk' : ¬((0 : ZMod d) = k + x.1) := fun h =>
    hk (by rw [e, eq_neg_iff_add_eq_zero]; exact h.symm)
  simp only [zeroSwap_simps, hk']

theorem amp_eq_zero_of_ne_kSol_01 (ρ : Outcome d) (xB : Fin (d + 1)) (hB : xB ≠ 0) (k : ZMod d)
    (hk : k ≠ kSol 0 xB ρ) :
    (krausB ρ).amp (xB, resAnc (ρ.1 + flag (0 : Fin (d + 1)), ρ.2.1 + flag xB, k)) = 0 := by
  obtain ⟨r1, r2, x, ⟨y, c'⟩, c⟩ := ρ
  have hfB : flag xB = 1 := flag_of_ne hB
  have e : kSol 0 xB (r1, r2, x, (y, c'), c) = msg xB - y.1 := by simp [kSol, hB]
  have hk' : ¬(msg xB = k + y.1) := fun h => hk (by rw [e, h, add_sub_cancel_right])
  simp only [zeroSwap_simps, hfB, hk']

theorem amp_eq_zero_of_ne_kSol_10 (ρ : Outcome d) (xA : Fin (d + 1)) (hA : xA ≠ 0) (k : ZMod d)
    (hk : k ≠ kSol xA 0 ρ) :
    (krausA ρ).amp (xA, resAnc (ρ.1 + flag xA, ρ.2.1 + flag (0 : Fin (d + 1)), k)) = 0 := by
  obtain ⟨r1, r2, x, ⟨y, c'⟩, c⟩ := ρ
  have hfA : flag xA = 1 := flag_of_ne hA
  have e : kSol xA 0 (r1, r2, x, (y, c'), c) = msg xA - x.1 := by simp [kSol, hA]
  have hk' : ¬(msg xA = k + x.1) := fun h => hk (by rw [e, h, add_sub_cancel_right])
  simp only [zeroSwap_simps, hfA, hk']

theorem amp_eq_zero_of_ne_kSol_11 (ρ : Outcome d) (xA xB : Fin (d + 1)) (hA : xA ≠ 0) (hB : xB ≠ 0)
    (k : ZMod d) (hk : k ≠ kSol xA xB ρ) :
    (krausA ρ).amp (xA, resAnc (ρ.1 + flag xA, ρ.2.1 + flag xB, k)) = 0 := by
  obtain ⟨r1, r2, x, ⟨y, c'⟩, c⟩ := ρ
  have hfA : flag xA = 1 := flag_of_ne hA
  have hfB : flag xB = 1 := flag_of_ne hB
  have e : kSol xA xB (r1, r2, x, (y, c'), c) = -x.1 := by simp [kSol, hA, hB]
  have hk' : ¬((0 : ZMod d) = k + x.1) := fun h =>
    hk (by rw [e, eq_neg_iff_add_eq_zero]; exact h.symm)
  simp only [zeroSwap_simps, hfA, hfB, hk']

theorem amp_product_eq_zero (ρ : Outcome d) (xA xB : Fin (d + 1)) (u : Res d)
    (hu : u ≠ uSol xA xB ρ) :
    (krausA ρ).amp (xA, resAnc u) * (krausB ρ).amp (xB, resAnc u) = 0 := by
  obtain ⟨u1, u2, k⟩ := u
  by_cases h1 : u1 + flag xA = ρ.1
  · by_cases h2 : u2 + flag xB = ρ.2.1
    · have e1 : u1 = ρ.1 + flag xA := zmod2_eq_add_of_add_eq h1
      have e2 : u2 = ρ.2.1 + flag xB := zmod2_eq_add_of_add_eq h2
      subst e1 e2
      have hk : k ≠ kSol xA xB ρ := fun hk => hu (by rw [uSol, hk])
      by_cases hA : xA = 0 <;> by_cases hB : xB = 0
      · subst hA hB
        rw [amp_eq_zero_of_ne_kSol_00 ρ k hk, zero_mul]
      · subst hA
        rw [amp_eq_zero_of_ne_kSol_01 ρ xB hB k hk, mul_zero]
      · subst hB
        rw [amp_eq_zero_of_ne_kSol_10 ρ xA hA k hk, zero_mul]
      · rw [amp_eq_zero_of_ne_kSol_11 ρ xA xB hA hB k hk, zero_mul]
    · rw [krausB, ColumnMonomial.comp_amp, ColumnMonomial.comp_amp, round2_amp, ite_eq_right h2]
      simp only [mul_zero]
  · rw [krausA, ColumnMonomial.comp_amp, ColumnMonomial.comp_amp, round1_amp, ite_eq_right h1]
    simp only [mul_zero, zero_mul]

theorem card_res : Fintype.card (Res d) = 4 * d := by
  simp only [Fintype.card_prod, ZMod.card]
  ring

theorem outcome_scalar :
    (Real.sqrt (Fintype.card (Res d)) : ℂ)⁻¹ * ((((Real.sqrt d)⁻¹ : ℝ) : ℂ) * (d : ℂ)⁻¹ * (1 / 2)) =
      ((4 * d ^ 2 : ℕ) : ℂ)⁻¹ := by
  have hsq : Real.sqrt (Fintype.card (Res d)) = 2 * Real.sqrt d := by
    rw [card_res, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _),
      show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hs : ((Real.sqrt d : ℝ) : ℂ) * ((Real.sqrt d : ℝ) : ℂ) = (d : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg d), Complex.ofReal_natCast]
  rw [hsq]
  push_cast
  rw [← hs]
  ring

theorem outcome_single (ρ : Outcome d) (xA xB : Fin (d + 1)) (ξA ξB : Loc d) :
    (Real.sqrt (Fintype.card (Res d)) : ℂ)⁻¹ *
        ∑ u : Res d, (krausA ρ).mat ξA (xA, resAnc u) * (krausB ρ).mat ξB (xB, resAnc u) =
      ((4 * d ^ 2 : ℕ) : ℂ)⁻¹ *
        (if ξA = ((zeroSwap d (xA, xB)).1, zeroAnc d) ∧
          ξB = ((zeroSwap d (xA, xB)).2, zeroAnc d) then 1 else 0) := by
  obtain ⟨hA, hB, hamp⟩ := outcome_sol ρ xA xB
  rw [Finset.sum_eq_single (uSol xA xB ρ)]
  · rw [ColumnMonomial.mat_apply, ColumnMonomial.mat_apply, hA, hB, ite_zero_mul_ite_zero, hamp]
    by_cases h : ξA = ((zeroSwap d (xA, xB)).1, zeroAnc d) ∧
        ξB = ((zeroSwap d (xA, xB)).2, zeroAnc d)
    · rw [ite_eq_left (And.intro h.1.symm h.2.symm), ite_eq_left h, mul_one, outcome_scalar]
    · have h' : ¬(((zeroSwap d (xA, xB)).1, zeroAnc d) = ξA ∧
          ((zeroSwap d (xA, xB)).2, zeroAnc d) = ξB) := fun e => h ⟨e.1.symm, e.2.symm⟩
      rw [ite_eq_right h', ite_eq_right h, mul_zero, mul_zero]
  · intro u _ hu
    rw [ColumnMonomial.mat_apply, ColumnMonomial.mat_apply, ite_zero_mul_ite_zero,
      amp_product_eq_zero ρ xA xB u hu, ite_self]
  · intro h
    exact absurd (Finset.mem_univ _) h

end

end B0059
