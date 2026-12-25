module

public import B0116.Words.Table
public import B0116.Information.Conditional

@[expose] public section

namespace B0116

open Finset Real

noncomputable section

section Filter

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B]

theorem sum_filter_fst (g : A × B → ℝ) (a : A) :
    ∑ r ∈ univ.filter (fun r => r.1 = a), g r = ∑ b, g (a, b) := by
  rw [sum_filter, Fintype.sum_prod_type, sum_eq_single a (fun x _ hx => by simp [hx]) (by simp)]
  simp

theorem sum_fst_eq_sum_ite (w : A × B → ℝ) (a : A) :
    ∑ b, w (a, b) = ∑ r, w r * if r.1 = a then 1 else 0 := by
  simp only [mul_ite, mul_one, mul_zero]
  rw [← sum_filter, sum_filter_fst]

end Filter

section Law

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

theorem sum_weight_abs_condEntropy_le {ε M : ℝ}
    (hM : ∀ (R : Type) [Fintype R] [DecidableEq R] (w : R → ℝ), (∀ a, 0 ≤ w a) →
      ∑ a, w a = 1 → ∀ (P : R → Prop) [DecidablePred P] (N : ℕ), 0 < N →
      ∑ z : Fin N → R, (∏ i, w (z i)) *
          |negMulLog (freq P z) - negMulLog (∑ a, w a * if P a then 1 else 0)| ≤ ε + M / N)
    (w : A × B → ℝ) (hw0 : ∀ r, 0 ≤ w r) (hw1 : ∑ r, w r = 1) (S : Finset (A × B))
    (hS : ∀ r ∉ S, w r = 0) {N : ℕ} (hN : 0 < N) :
    ∑ z : Fin N → A × B, (∏ i, w (z i)) * |condEntropy (empiricalLaw z) - condEntropy w| ≤
      (#S + #(S.image Prod.fst)) * (ε + M / N) := by
  have hW0 : ∀ z : Fin N → A × B, 0 ≤ ∏ i, w (z i) := fun z => prod_nonneg fun i _ => hw0 _
  have hpt : ∀ z : Fin N → A × B, |condEntropy (empiricalLaw z) - condEntropy w| ≤
      ∑ r, |negMulLog (empiricalLaw z r) - negMulLog (w r)| +
        ∑ a, |negMulLog (∑ b, empiricalLaw z (a, b)) - negMulLog (∑ b, w (a, b))| := by
    intro z
    rw [condEntropy_eq, condEntropy_eq]
    have e : ∑ r, negMulLog (empiricalLaw z r) - ∑ a, negMulLog (∑ b, empiricalLaw z (a, b)) -
        (∑ r, negMulLog (w r) - ∑ a, negMulLog (∑ b, w (a, b))) =
        ∑ r, (negMulLog (empiricalLaw z r) - negMulLog (w r)) -
          ∑ a, (negMulLog (∑ b, empiricalLaw z (a, b)) - negMulLog (∑ b, w (a, b))) := by
      rw [sum_sub_distrib, sum_sub_distrib]
      ring
    rw [e]
    exact (abs_sub _ _).trans (add_le_add (abs_sum_le_sum_abs _ _) (abs_sum_le_sum_abs _ _))
  have hterm1 : ∀ r, ∑ z : Fin N → A × B, (∏ i, w (z i)) *
      |negMulLog (empiricalLaw z r) - negMulLog (w r)| ≤ if r ∈ S then ε + M / N else 0 := by
    intro r
    by_cases hr : r ∈ S
    · rw [ite_eq_left hr]
      have h := hM (A × B) w hw0 hw1 (· = r) N hN
      have e1 : ∑ a, w a * (if a = r then (1 : ℝ) else 0) = w r := by simp
      rw [e1] at h
      exact h
    · rw [ite_eq_right hr]
      refine le_of_eq (sum_eq_zero fun z _ => ?_)
      by_cases hz : ∏ i, w (z i) = 0
      · rw [hz, zero_mul]
      · rw [empiricalLaw_eq_zero_of_weight hz (hS r hr), hS r hr, sub_self, abs_zero, mul_zero]
  have hterm2 : ∀ a, ∑ z : Fin N → A × B, (∏ i, w (z i)) *
      |negMulLog (∑ b, empiricalLaw z (a, b)) - negMulLog (∑ b, w (a, b))| ≤
        if a ∈ S.image Prod.fst then ε + M / N else 0 := by
    intro a
    by_cases ha : a ∈ S.image Prod.fst
    · rw [ite_eq_left ha]
      have hfX : ∀ z : Fin N → A × B, ∑ b, empiricalLaw z (a, b) = freq (fun r => r.1 = a) z :=
        fun z => by rw [← sum_filter_fst, sum_empiricalLaw_filter]
      simp only [hfX, sum_fst_eq_sum_ite w a]
      exact hM (A × B) w hw0 hw1 (fun r => r.1 = a) N hN
    · rw [ite_eq_right ha]
      have hw0a : ∀ b, w (a, b) = 0 := fun b => hS _ fun h => ha (mem_image_of_mem Prod.fst h)
      refine le_of_eq (sum_eq_zero fun z _ => ?_)
      by_cases hz : ∏ i, w (z i) = 0
      · rw [hz, zero_mul]
      · simp only [empiricalLaw_eq_zero_of_weight hz (hw0a _), hw0a, sum_const_zero, sub_self,
          abs_zero, mul_zero]
  calc ∑ z : Fin N → A × B, (∏ i, w (z i)) * |condEntropy (empiricalLaw z) - condEntropy w|
      ≤ ∑ z : Fin N → A × B, (∏ i, w (z i)) *
          (∑ r, |negMulLog (empiricalLaw z r) - negMulLog (w r)| +
            ∑ a, |negMulLog (∑ b, empiricalLaw z (a, b)) - negMulLog (∑ b, w (a, b))|) :=
        sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hpt z) (hW0 z)
    _ = ∑ r, ∑ z : Fin N → A × B, (∏ i, w (z i)) *
            |negMulLog (empiricalLaw z r) - negMulLog (w r)| +
          ∑ a, ∑ z : Fin N → A × B, (∏ i, w (z i)) *
            |negMulLog (∑ b, empiricalLaw z (a, b)) - negMulLog (∑ b, w (a, b))| := by
        simp only [mul_add, mul_sum]
        rw [sum_add_distrib]
        congr 1 <;> exact sum_comm
    _ ≤ ∑ r, (if r ∈ S then ε + M / N else 0) +
          ∑ a, (if a ∈ S.image Prod.fst then ε + M / N else 0) :=
        add_le_add (sum_le_sum fun r _ => hterm1 r) (sum_le_sum fun a _ => hterm2 a)
    _ = (#S + #(S.image Prod.fst)) * (ε + M / N) := by
        rw [sum_ite_mem, sum_ite_mem, univ_inter, univ_inter, sum_const, sum_const, nsmul_eq_mul,
          nsmul_eq_mul]
        ring

theorem exists_sum_weight_abs_condEntropy_le {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, ∀ (A B : Type) [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
      (w : A × B → ℝ), (∀ r, 0 ≤ w r) → ∑ r, w r = 1 → ∀ S : Finset (A × B),
      (∀ r ∉ S, w r = 0) → ∀ N : ℕ, 0 < N →
      ∑ z : Fin N → A × B, (∏ i, w (z i)) * |condEntropy (empiricalLaw z) - condEntropy w| ≤
        (#S + #(S.image Prod.fst)) * (ε + M / N) := by
  obtain ⟨M, hM⟩ := exists_sum_weight_negMulLog_freq_le hε
  exact ⟨M, fun A B _ _ _ _ w hw0 hw1 S hS N hN =>
    sum_weight_abs_condEntropy_le hM w hw0 hw1 S hS hN⟩

omit [DecidableEq A] [DecidableEq B] in
theorem sum_weight_comp_swap {N : ℕ} (w : A × B → ℝ) (F : (Fin N → B × A) → ℝ) :
    ∑ z : Fin N → A × B, (∏ i, w (z i)) * F (fun i => (z i).swap) =
      ∑ z : Fin N → B × A, (∏ i, w (z i).swap) * F z :=
  Equiv.sum_comp (Equiv.arrowCongr (Equiv.refl (Fin N)) (Equiv.prodComm A B))
    fun z : Fin N → B × A => (∏ i, w (z i).swap) * F z

omit [Fintype A] [Fintype B] in
theorem empiricalLaw_swap {N : ℕ} (z : Fin N → A × B) (r : B × A) :
    empiricalLaw (fun i => (z i).swap) r = empiricalLaw z r.swap := by
  simp only [empiricalLaw, freq]
  congr 3
  ext i
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro h
    rw [← h, Prod.swap_swap]
  · rintro h
    rw [h, Prod.swap_swap]

end Law

section Bits

variable {A : Type} [Fintype A] [DecidableEq A] {N : ℕ}

omit [Fintype A] in
theorem jointType_eq_mul (hN : 0 < N) (z : Fin N → A × A) (r : A × A) :
    (jointType (fun i => (z i).1) (fun i => (z i).2) r : ℝ) = N * empiricalLaw z r := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simp only [empiricalLaw, freq, jointType, Prod.mk.eta]
  field_simp

theorem letterCount_eq_mul (hN : 0 < N) (z : Fin N → A × A) (a : A) :
    (letterCount (fun i => (z i).1) a : ℝ) = N * ∑ b, empiricalLaw z (a, b) := by
  rw [← sum_jointType_snd (fun i => (z i).1) (fun i => (z i).2) a]
  push_cast
  rw [mul_sum]
  exact sum_congr rfl fun b _ => jointType_eq_mul hN z (a, b)

theorem jointTypeCondEntropy_div (hN : 0 < N) (z : Fin N → A × A) :
    jointTypeCondEntropy (fun i => (z i).1) (fun i => (z i).2) / N =
      condEntropy (empiricalLaw z) := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  rw [div_eq_iff hN'.ne', condEntropy_eq, jointTypeCondEntropy]
  simp only [jointType_eq_mul hN, letterCount_eq_mul hN, negMulLog_mul]
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, ← mul_sum, ← mul_sum]
  have h1 : ∑ r, empiricalLaw z r = 1 := sum_empiricalLaw z hN
  have h2 : ∑ a, ∑ b, empiricalLaw z (a, b) = 1 := by
    have h := h1
    rwa [Fintype.sum_prod_type] at h
  rw [h1, h2]
  ring

def wordEntropyBits (z : Fin N → A × A) : ℝ :=
  typeEntropyBits (fun i => (z i).1) (fun i => (z i).2) / N

def lawEntropyBits (ν : A × A → ℝ) : ℝ :=
  max (condEntropy ν) (condEntropy fun r => ν r.swap) / Real.log 2

theorem wordEntropyBits_eq (hN : 0 < N) (z : Fin N → A × A) :
    wordEntropyBits z = lawEntropyBits (empiricalLaw z) := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have h1 := jointTypeCondEntropy_div hN z
  have h2 := jointTypeCondEntropy_div hN fun i => (z i).swap
  have e : (empiricalLaw fun i => (z i).swap) = fun r : A × A => empiricalLaw z r.swap :=
    funext fun r => empiricalLaw_swap z r
  rw [e] at h2
  unfold wordEntropyBits typeEntropyBits lawEntropyBits
  rw [div_right_comm, ← max_div_div_right hN'.le, h1]
  exact congrArg (fun t => max _ t / Real.log 2) h2

theorem sum_weight_wordEntropyBits_le (hN : 0 < N) (ν : A × A → ℝ) (hν0 : ∀ r, 0 ≤ ν r)
    (hν1 : ∑ r, ν r = 1) :
    ∑ z : Fin N → A × A, (∏ i, ν (z i)) * wordEntropyBits z ≤
      (condEntropy ν + condEntropy fun r => ν r.swap) / Real.log 2 := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hW0 : ∀ z : Fin N → A × A, 0 ≤ ∏ i, ν (z i) := fun z => prod_nonneg fun i _ => hν0 _
  have hW1 : ∑ z : Fin N → A × A, ∏ i, ν (z i) = 1 := sum_weight ν hν1
  have hJ1 := sum_mul_condEntropy_le univ (fun z : Fin N → A × A => ∏ i, ν (z i))
    (fun z => empiricalLaw z) (fun z _ => hW0 z) hW1 fun z _ r => empiricalLaw_nonneg z r
  have hJ2 := sum_mul_condEntropy_le univ (fun z : Fin N → A × A => ∏ i, ν (z i))
    (fun z r => empiricalLaw z r.swap) (fun z _ => hW0 z) hW1
    fun z _ r => empiricalLaw_nonneg z _
  have e1 : (fun r => ∑ z : Fin N → A × A, (∏ i, ν (z i)) * empiricalLaw z r) = ν :=
    funext fun r => sum_weight_empiricalLaw ν hν1 hN r
  have e2 : (fun r : A × A => ∑ z : Fin N → A × A, (∏ i, ν (z i)) * empiricalLaw z r.swap) =
      fun r => ν r.swap :=
    funext fun r => sum_weight_empiricalLaw ν hν1 hN r.swap
  rw [e1] at hJ1
  rw [e2] at hJ2
  have hpt : ∀ z : Fin N → A × A, wordEntropyBits z ≤
      (condEntropy (empiricalLaw z) + condEntropy fun r => empiricalLaw z r.swap) / Real.log 2 := by
    intro z
    rw [wordEntropyBits_eq hN, lawEntropyBits]
    refine div_le_div_of_nonneg_right (max_le ?_ ?_) hl.le
    · linarith [condEntropy_nonneg fun r => empiricalLaw_nonneg z r.swap]
    · linarith [condEntropy_nonneg fun r => empiricalLaw_nonneg z r]
  calc ∑ z : Fin N → A × A, (∏ i, ν (z i)) * wordEntropyBits z
      ≤ ∑ z : Fin N → A × A, (∏ i, ν (z i)) *
          ((condEntropy (empiricalLaw z) + condEntropy fun r => empiricalLaw z r.swap) /
            Real.log 2) :=
        sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hpt z) (hW0 z)
    _ = (∑ z : Fin N → A × A, (∏ i, ν (z i)) * condEntropy (empiricalLaw z) +
          ∑ z : Fin N → A × A, (∏ i, ν (z i)) * condEntropy fun r => empiricalLaw z r.swap) /
            Real.log 2 := by
        rw [← sum_add_distrib, sum_div]
        refine sum_congr rfl fun z _ => ?_
        ring
    _ ≤ (condEntropy ν + condEntropy fun r => ν r.swap) / Real.log 2 :=
        div_le_div_of_nonneg_right (add_le_add hJ1 hJ2) hl.le

theorem sum_weight_abs_wordEntropyBits_le {ε M : ℝ} (hε : 0 < ε) (hM0 : 0 ≤ M)
    (hM : ∀ (R : Type) [Fintype R] [DecidableEq R] (w : R → ℝ), (∀ a, 0 ≤ w a) →
      ∑ a, w a = 1 → ∀ (P : R → Prop) [DecidablePred P] (N : ℕ), 0 < N →
      ∑ z : Fin N → R, (∏ i, w (z i)) *
          |negMulLog (freq P z) - negMulLog (∑ a, w a * if P a then 1 else 0)| ≤ ε + M / N)
    (hN : 0 < N) (ν : A × A → ℝ) (hν0 : ∀ r, 0 ≤ ν r) (hν1 : ∑ r, ν r = 1)
    (S : Finset (A × A)) (hS : ∀ r ∉ S, ν r = 0) :
    ∑ z : Fin N → A × A, (∏ i, ν (z i)) * |wordEntropyBits z - lawEntropyBits ν| ≤
      4 * #S * (ε + M / N) / Real.log 2 := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hW0 : ∀ z : Fin N → A × A, 0 ≤ ∏ i, ν (z i) := fun z => prod_nonneg fun i _ => hν0 _
  have hc : 0 ≤ ε + M / N := by positivity
  have h1 := sum_weight_abs_condEntropy_le hM ν hν0 hν1 S hS hN
  have hν1' : ∑ r : A × A, ν r.swap = 1 := (Equiv.sum_comp (Equiv.prodComm A A) ν).trans hν1
  have hS' : ∀ r ∉ S.image Prod.swap, ν r.swap = 0 := fun r hr =>
    hS _ fun h => hr (mem_image.2 ⟨r.swap, h, Prod.swap_swap r⟩)
  have h2 := sum_weight_abs_condEntropy_le hM (fun r => ν r.swap) (fun r => hν0 _) hν1'
    (S.image Prod.swap) hS' hN
  have h2' : ∑ z : Fin N → A × A, (∏ i, ν (z i)) *
      |(condEntropy fun r => empiricalLaw z r.swap) - condEntropy fun r => ν r.swap| ≤
        (#(S.image Prod.swap) + #((S.image Prod.swap).image Prod.fst)) * (ε + M / N) := by
    refine le_trans (le_of_eq ?_) h2
    rw [← sum_weight_comp_swap ν
      (fun z' => |condEntropy (empiricalLaw z') - condEntropy fun r => ν r.swap|)]
    refine sum_congr rfl fun z _ => ?_
    have e : (fun r : A × A => empiricalLaw z r.swap) = empiricalLaw fun i => (z i).swap :=
      funext fun r => (empiricalLaw_swap z r).symm
    rw [e]
  have hpt : ∀ z : Fin N → A × A, |wordEntropyBits z - lawEntropyBits ν| ≤
      (|condEntropy (empiricalLaw z) - condEntropy ν| +
        |(condEntropy fun r => empiricalLaw z r.swap) - condEntropy fun r => ν r.swap|) /
          Real.log 2 := by
    intro z
    rw [wordEntropyBits_eq hN, lawEntropyBits, lawEntropyBits, ← sub_div, abs_div,
      abs_of_pos hl]
    exact div_le_div_of_nonneg_right ((abs_max_sub_max_le_max _ _ _ _).trans
      (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _))) hl.le
  have hcard1 : #(S.image Prod.fst) ≤ #S := card_image_le
  have hcard2 : #(S.image Prod.swap) ≤ #S := card_image_le
  have hcard3 : #((S.image Prod.swap).image Prod.fst) ≤ #S := card_image_le.trans hcard2
  have hb : ((#S + #(S.image Prod.fst) : ℕ) : ℝ) * (ε + M / N) +
      ((#(S.image Prod.swap) + #((S.image Prod.swap).image Prod.fst) : ℕ) : ℝ) * (ε + M / N) ≤
        4 * #S * (ε + M / N) := by
    have e1 : ((#S + #(S.image Prod.fst) : ℕ) : ℝ) ≤ 2 * #S := by
      push_cast
      have : ((#(S.image Prod.fst) : ℕ) : ℝ) ≤ #S := by exact_mod_cast hcard1
      linarith
    have e2 : ((#(S.image Prod.swap) + #((S.image Prod.swap).image Prod.fst) : ℕ) : ℝ) ≤
        2 * #S := by
      push_cast
      have : ((#(S.image Prod.swap) : ℕ) : ℝ) ≤ #S := by exact_mod_cast hcard2
      have : ((#((S.image Prod.swap).image Prod.fst) : ℕ) : ℝ) ≤ #S := by exact_mod_cast hcard3
      linarith
    nlinarith [mul_le_mul_of_nonneg_right e1 hc, mul_le_mul_of_nonneg_right e2 hc]
  push_cast at h1 h2' hb
  calc ∑ z : Fin N → A × A, (∏ i, ν (z i)) * |wordEntropyBits z - lawEntropyBits ν|
      ≤ ∑ z : Fin N → A × A, (∏ i, ν (z i)) *
          ((|condEntropy (empiricalLaw z) - condEntropy ν| +
            |(condEntropy fun r => empiricalLaw z r.swap) - condEntropy fun r => ν r.swap|) /
              Real.log 2) :=
        sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hpt z) (hW0 z)
    _ = (∑ z : Fin N → A × A, (∏ i, ν (z i)) * |condEntropy (empiricalLaw z) - condEntropy ν| +
          ∑ z : Fin N → A × A, (∏ i, ν (z i)) *
            |(condEntropy fun r => empiricalLaw z r.swap) - condEntropy fun r => ν r.swap|) /
              Real.log 2 := by
        rw [← sum_add_distrib, sum_div]
        refine sum_congr rfl fun z _ => ?_
        ring
    _ ≤ 4 * #S * (ε + M / N) / Real.log 2 :=
        div_le_div_of_nonneg_right (by linarith) hl.le

end Bits

end

end B0116
