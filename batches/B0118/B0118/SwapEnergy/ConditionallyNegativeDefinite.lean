module

public import B0118.SwapEnergy.TwoParticle
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

namespace B0118

open Finset Filter

noncomputable section

def halfAmplitude (m : ℕ) : Fin 2 × Fin m → Fin 2 × Fin m → ℝ := fun x y =>
  if x.1 = y.1 then (if x.2 = y.2 then 0 else 1 / ((m : ℝ) - 1)) else if x.2 = y.2 then 1 else 0

def halfSign (m : ℕ) : Fin 2 × Fin m → ℝ := fun x => if x.1 = 0 then 1 else -1

theorem halfAmplitude_symm (m : ℕ) (x y : Fin 2 × Fin m) :
    halfAmplitude m x y = halfAmplitude m y x := by
  simp only [halfAmplitude, eq_comm]

theorem halfAmplitude_self (m : ℕ) (x : Fin 2 × Fin m) : halfAmplitude m x x = 0 := by
  simp [halfAmplitude]

theorem halfAmplitude_apply (m : ℕ) (s r : Fin 2) (b e : Fin m) :
    halfAmplitude m (s, b) (r, e) =
      if b = e then (if s = r then 0 else 1) else (if s = r then 1 / ((m : ℝ) - 1) else 0) := by
  dsimp only [halfAmplitude]
  split_ifs <;> rfl

theorem sum_sq_ite_same {m : ℕ} (b : Fin m) (P Q P' Q' : ℝ) :
    ∑ e, ((if b = e then P else Q) - (if b = e then P' else Q')) ^ 2 =
      (P - P') ^ 2 + ((m : ℝ) - 1) * (Q - Q') ^ 2 := by
  have hm : 1 ≤ m := b.pos
  rw [← Finset.add_sum_erase univ _ (mem_univ b)]
  have h : ∀ e ∈ univ.erase b,
      ((if b = e then P else Q) - (if b = e then P' else Q')) ^ 2 = (Q - Q') ^ 2 := by
    intro e he
    have hbe : ¬ b = e := (Finset.ne_of_mem_erase he).symm
    simp only [hbe, ite_false]
  rw [Finset.sum_congr rfl h, Finset.sum_const, Finset.card_erase_of_mem (mem_univ b),
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hm]
  simp only [ite_true, Nat.cast_one]

theorem sum_sq_ite_ne {m : ℕ} {b b' : Fin m} (hb : b ≠ b') (P Q P' Q' : ℝ) :
    ∑ e, ((if b = e then P else Q) - (if b' = e then P' else Q')) ^ 2 =
      (P - Q') ^ 2 + (Q - P') ^ 2 + ((m : ℝ) - 2) * (Q - Q') ^ 2 := by
  have hm : 2 ≤ m := by
    have := b.isLt
    have := b'.isLt
    by_contra hc
    exact hb (Fin.ext (by omega))
  rw [sum_eq_add_add_sum_erase _ hb]
  have h : ∀ e ∈ (univ.erase b).erase b',
      ((if b = e then P else Q) - (if b' = e then P' else Q')) ^ 2 = (Q - Q') ^ 2 := by
    intro e he
    have h1 : ¬ b' = e := (Finset.ne_of_mem_erase he).symm
    have h2 : ¬ b = e := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase he)).symm
    simp only [h1, h2, ite_false]
  have hc : (((univ : Finset (Fin m)).erase b).erase b').card = m - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hb.symm, mem_univ b'⟩),
      Finset.card_erase_of_mem (mem_univ b), Finset.card_univ, Fintype.card_fin]
    omega
  rw [Finset.sum_congr rfl h, Finset.sum_const, hc, nsmul_eq_mul, Nat.cast_sub hm]
  simp only [ite_true, hb, Ne.symm hb, ite_false, Nat.cast_ofNat]

theorem swapEnergy_halfAmplitude {m : ℕ} (hm : 3 ≤ m) (s t : Fin 2) (b b' : Fin m) :
    swapEnergy 2 (twoParticleVector (halfAmplitude m)) (s, b) (t, b') =
      if s = t then (if b = b' then 0 else 2)
      else (if b = b' then 2 * (1 / ((m : ℝ) - 1)) else 2 * (1 - 1 / ((m : ℝ) - 1))) := by
  have hm1 : (m : ℝ) - 1 ≠ 0 := by
    have : (3 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have ha : ((m : ℝ) - 1) * (1 / ((m : ℝ) - 1)) = 1 := by field_simp
  by_cases hx : (s, b) = (t, b')
  · simp only [Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl⟩ := hx
    simp [swapEnergy_self]
  rw [swapEnergy_twoParticleVector_eq _ (halfAmplitude_symm m) (halfAmplitude_self m) hx,
    Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [halfAmplitude_apply]
  generalize ha_def : 1 / ((m : ℝ) - 1) = a at ha ⊢
  by_cases hb : b = b'
  · subst hb
    have hst : s ≠ t := fun h => hx (by rw [h])
    rw [sum_sq_ite_same, sum_sq_ite_same]
    fin_cases s <;> fin_cases t <;> simp at hst ⊢ <;>
      linear_combination (2 * a) * ha
  · rw [sum_sq_ite_ne hb, sum_sq_ite_ne hb]
    fin_cases s <;> fin_cases t <;> simp [hb] <;>
      first | ring1 | linear_combination (2 * a) * ha

theorem sum_sum_ite_eq {m : ℕ} (X Y : ℝ) :
    ∑ b : Fin m, ∑ b' : Fin m, (if b = b' then X else Y) = m * X + m * ((m : ℝ) - 1) * Y := by
  have h : ∀ b : Fin m, ∑ b' : Fin m, (if b = b' then X else Y) = X + ((m : ℝ) - 1) * Y := by
    intro b
    have hm : 1 ≤ m := b.pos
    rw [← Finset.add_sum_erase univ _ (mem_univ b)]
    have h' : ∀ e ∈ univ.erase b, (if b = e then X else Y) = Y := fun e he => by
      simp only [(Finset.ne_of_mem_erase he).symm, ite_false]
    rw [Finset.sum_congr rfl h', Finset.sum_const, Finset.card_erase_of_mem (mem_univ b),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hm]
    simp only [ite_true, Nat.cast_one]
  rw [Finset.sum_congr rfl fun b _ => h b, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

theorem ite_rpow (q : Prop) [Decidable q] (A B α : ℝ) :
    (if q then A else B) ^ α = if q then A ^ α else B ^ α := by
  split_ifs <;> rfl

theorem halfSign_mul (m : ℕ) (s t : Fin 2) (b b' : Fin m) :
    halfSign m (s, b) * halfSign m (t, b') = if s = t then 1 else -1 := by
  fin_cases s <;> fin_cases t <;> simp [halfSign]

theorem sum_halfSign (m : ℕ) : ∑ x, halfSign m x = 0 := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  simp [halfSign]

theorem sum_rpow_swapEnergy {m : ℕ} (hm : 3 ≤ m) {α : ℝ} (hα : 0 < α) :
    ∑ x, ∑ y, halfSign m x * halfSign m y *
        swapEnergy 2 (twoParticleVector (halfAmplitude m)) x y ^ α =
      2 * m * 2 ^ α *
        (((m : ℝ) - 1) * (1 - (1 - 1 / ((m : ℝ) - 1)) ^ α) - ((m : ℝ) - 1) ^ (-α)) := by
  have hm1 : (1 : ℝ) < (m : ℝ) - 1 := by
    have : (3 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have ha0 : 0 ≤ 1 / ((m : ℝ) - 1) := by positivity
  have ha1 : 1 / ((m : ℝ) - 1) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have key : ∀ s t : Fin 2, ∑ b : Fin m, ∑ b' : Fin m, halfSign m (s, b) * halfSign m (t, b') *
      swapEnergy 2 (twoParticleVector (halfAmplitude m)) (s, b) (t, b') ^ α =
      if s = t then m * ((m : ℝ) - 1) * 2 ^ α
      else -(m * (2 * (1 / ((m : ℝ) - 1))) ^ α +
        m * ((m : ℝ) - 1) * (2 * (1 - 1 / ((m : ℝ) - 1))) ^ α) := by
    intro s t
    simp only [halfSign_mul, swapEnergy_halfAmplitude hm, ite_rpow]
    by_cases hst : s = t
    · simp only [hst, eq_self, ite_true, one_mul, Real.zero_rpow hα.ne']
      rw [sum_sum_ite_eq]
      ring
    · simp only [hst, ite_false, neg_one_mul, Finset.sum_neg_distrib]
      rw [sum_sum_ite_eq]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Finset.sum_add_distrib]
  rw [key, key, key, key]
  simp only [show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide, eq_self, ite_true,
    ite_false]
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) ha0,
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by linarith : (0 : ℝ) ≤ 1 - 1 / ((m : ℝ) - 1)),
    one_div, Real.inv_rpow (by linarith), ← Real.rpow_neg (by linarith)]
  ring

theorem min_le_mul_one_sub_rpow {m : ℕ} (hm : 3 ≤ m) {α : ℝ} (hα : 0 < α) :
    min α 1 ≤ ((m : ℝ) - 1) * (1 - (1 - 1 / ((m : ℝ) - 1)) ^ α) := by
  have hm1 : (1 : ℝ) < (m : ℝ) - 1 := by
    have : (3 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hpos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have ha0 : 0 < 1 / ((m : ℝ) - 1) := by positivity
  have ha1 : 1 / ((m : ℝ) - 1) < 1 := by
    rw [div_lt_one hpos]
    exact hm1
  have hmul : ((m : ℝ) - 1) * (1 / ((m : ℝ) - 1)) = 1 := by field_simp
  rcases le_total α 1 with h1 | h1
  · have hb := rpow_one_add_le_one_add_mul_self (s := -(1 / ((m : ℝ) - 1)))
      (by linarith) hα.le h1
    rw [min_eq_left h1]
    have : ((m : ℝ) - 1) * (α * (1 / ((m : ℝ) - 1))) ≤
        ((m : ℝ) - 1) * (1 - (1 - 1 / ((m : ℝ) - 1)) ^ α) := by
      apply mul_le_mul_of_nonneg_left _ hpos.le
      rw [← sub_eq_add_neg] at hb
      linarith
    calc α = ((m : ℝ) - 1) * (α * (1 / ((m : ℝ) - 1))) := by
          rw [mul_left_comm, hmul, mul_one]
      _ ≤ _ := this
  · rw [min_eq_right h1]
    have hle : (1 - 1 / ((m : ℝ) - 1)) ^ α ≤ (1 - 1 / ((m : ℝ) - 1)) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (by linarith) (by linarith) h1
    rw [Real.rpow_one] at hle
    have : ((m : ℝ) - 1) * (1 / ((m : ℝ) - 1)) ≤
        ((m : ℝ) - 1) * (1 - (1 - 1 / ((m : ℝ) - 1)) ^ α) :=
      mul_le_mul_of_nonneg_left (by linarith) hpos.le
    linarith

theorem exists_large_index {α : ℝ} (hα : 0 < α) :
    ∃ m : ℕ, 3 ≤ m ∧ ((m : ℝ) - 1) ^ (-α) < min α 1 := by
  have hsub : Tendsto (fun m : ℕ => (m : ℝ) - 1) atTop atTop :=
    (tendsto_atTop_add_const_right _ (-1) tendsto_natCast_atTop_atTop).congr fun m => by ring
  have hlim : Tendsto (fun m : ℕ => ((m : ℝ) - 1) ^ (-α)) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop hα).comp hsub
  have hev := hlim.eventually (gt_mem_nhds (lt_min hα one_pos))
  obtain ⟨m, hm⟩ := (hev.and (eventually_ge_atTop 3)).exists
  exact ⟨m, hm.2, hm.1⟩

theorem swapEnergy_power_not_conditionally_negative_definite :
    Statements.SwapEnergyPowerNotConditionallyNegativeDefinite := by
  intro α hα
  refine ⟨exists_large_index hα, fun m hm => ?_⟩
  intro u c S
  have hS := sum_rpow_swapEnergy hm hα
  have hB := min_le_mul_one_sub_rpow hm hα
  refine ⟨sum_halfSign m, hS, fun hlt => ?_⟩
  change 0 < ∑ x, ∑ y, halfSign m x * halfSign m y *
    swapEnergy 2 (twoParticleVector (halfAmplitude m)) x y ^ α
  rw [hS]
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have h2 : (0 : ℝ) < 2 ^ α := Real.rpow_pos_of_pos two_pos α
  have hbr : 0 < ((m : ℝ) - 1) * (1 - (1 - 1 / ((m : ℝ) - 1)) ^ α) - ((m : ℝ) - 1) ^ (-α) := by
    linarith
  exact mul_pos (mul_pos (mul_pos two_pos hm0) h2) hbr

end

end B0118
