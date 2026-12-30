module

public import B0192.Rational.NatOrdinal

@[expose] public section

namespace B0192

noncomputable section

namespace NatOrdinal

theorem omegaPow_ne_zero (e : NatOrdinal) : omegaPow e ≠ 0 := fun h => by
  have h' := congrArg log h
  rw [log_omegaPow, log_zero] at h'
  exact WithBot.coe_ne_bot h'

theorem omegaPow_pos (e : NatOrdinal) : 0 < omegaPow e :=
  lt_of_le_of_ne (zero_le _) (omegaPow_ne_zero e).symm

theorem monotone_log : Monotone log := fun _ _ h => log_mono h

theorem unbotD_mono {x y : WithBot NatOrdinal} (h : x ≤ y) : x.unbotD 0 ≤ y.unbotD 0 := by
  induction x using WithBot.recBotCoe with
  | bot => exact zero_le _
  | coe a =>
    induction y using WithBot.recBotCoe with
    | bot => exact absurd h (by simp)
    | coe b =>
      rw [WithBot.unbotD_coe, WithBot.unbotD_coe]
      exact WithBot.coe_le_coe.1 h

theorem unbotD_max (x y : WithBot NatOrdinal) :
    (max x y).unbotD 0 = max (x.unbotD 0) (y.unbotD 0) :=
  Monotone.map_max fun _ _ h => unbotD_mono h

def logLog (a : NatOrdinal) : WithBot NatOrdinal :=
  log ((log a).unbotD 0)

theorem logLog_zero : logLog 0 = ⊥ := by
  rw [logLog, log_zero, WithBot.unbotD_bot, log_zero]

theorem logLog_add (a b : NatOrdinal) : logLog (a + b) = max (logLog a) (logLog b) := by
  rw [logLog, logLog, logLog, log_add, unbotD_max]
  exact monotone_log.map_max

theorem logLog_mul_of_ne_zero {a b : NatOrdinal} (ha : a ≠ 0) (hb : b ≠ 0) :
    logLog (a * b) = max (logLog a) (logLog b) := by
  obtain ⟨x, hx⟩ := exists_log_eq ha
  obtain ⟨y, hy⟩ := exists_log_eq hb
  rw [logLog, logLog, logLog, log_mul, hx, hy, ← WithBot.coe_add, WithBot.unbotD_coe,
    WithBot.unbotD_coe, WithBot.unbotD_coe, log_add]

theorem logLog_mul_le (a b : NatOrdinal) : logLog (a * b) ≤ max (logLog a) (logLog b) := by
  by_cases ha : a = 0
  · rw [ha, zero_mul, logLog_zero]
    exact bot_le
  by_cases hb : b = 0
  · rw [hb, mul_zero, logLog_zero]
    exact bot_le
  exact (logLog_mul_of_ne_zero ha hb).le

theorem logLog_omegaPow_omegaPow (x : NatOrdinal) : logLog (omegaPow (omegaPow x)) = x := by
  rw [logLog, log_omegaPow, WithBot.unbotD_coe, log_omegaPow]

theorem logLog_lt_self {a : NatOrdinal} (h : a < epsilonZero) (ha : a ≠ 0) :
    logLog a < a := by
  obtain ⟨e, he⟩ := exists_log_eq ha
  have h1 : (e : WithBot NatOrdinal) < a := he ▸ log_lt_self h ha
  rw [logLog, he, WithBot.unbotD_coe]
  by_cases he0 : e = 0
  · rw [he0, log_zero]
    exact WithBot.bot_lt_coe a
  · exact (log_lt_self ((WithBot.coe_lt_coe.1 h1).trans h) he0).trans h1

theorem lt_omegaPow_omegaPow_of_logLog_lt {a x : NatOrdinal} (h : logLog a < x) :
    a < omegaPow (omegaPow x) := by
  by_cases ha : a = 0
  · rw [ha]
    exact omegaPow_pos _
  obtain ⟨e, he⟩ := exists_log_eq ha
  rw [logLog, he, WithBot.unbotD_coe] at h
  exact lt_omegaPow_of_log_lt (by rw [he]; exact WithBot.coe_lt_coe.2 (lt_omegaPow_of_log_lt h))

theorem log_sum_le {ι : Type*} (s : Finset ι) (a : ι → NatOrdinal) {x : WithBot NatOrdinal}
    (h : ∀ i ∈ s, log (a i) ≤ x) : log (∑ i ∈ s, a i) ≤ x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, log_zero]
    exact bot_le
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, log_add]
    exact max_le (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem exists_log_eq_of_log_sum {ι : Type*} (s : Finset ι) (a : ι → NatOrdinal)
    {x : WithBot NatOrdinal} (h : log (∑ i ∈ s, a i) = x) (hx : x ≠ ⊥) :
    ∃ i ∈ s, log (a i) = x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, log_zero] at h
    exact absurd h.symm hx
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, log_add] at h
    rcases le_total (log (a i)) (log (∑ j ∈ s, a j)) with hle | hle
    · rw [max_eq_right hle] at h
      obtain ⟨j, hj, hj'⟩ := ih h
      exact ⟨j, Finset.mem_insert_of_mem hj, hj'⟩
    · rw [max_eq_left hle] at h
      exact ⟨i, Finset.mem_insert_self i s, h⟩

theorem logLog_sum_le {ι : Type*} (s : Finset ι) (a : ι → NatOrdinal) {x : WithBot NatOrdinal}
    (h : ∀ i ∈ s, logLog (a i) ≤ x) : logLog (∑ i ∈ s, a i) ≤ x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, logLog_zero]
    exact bot_le
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, logLog_add]
    exact max_le (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem add_eq_add_of_le {a b a' b' : WithBot NatOrdinal} (ha : a' ≤ a) (hb : b' ≤ b)
    (h : a' + b' = a + b) (hne : a + b ≠ ⊥) : a' = a ∧ b' = b := by
  induction a using WithBot.recBotCoe with
  | bot => exact absurd (WithBot.bot_add b) hne
  | coe x =>
    induction b using WithBot.recBotCoe with
    | bot => exact absurd (WithBot.add_bot _) hne
    | coe y =>
      induction a' using WithBot.recBotCoe with
      | bot =>
        rw [WithBot.bot_add, ← WithBot.coe_add] at h
        exact absurd h.symm WithBot.coe_ne_bot
      | coe x' =>
        induction b' using WithBot.recBotCoe with
        | bot =>
          rw [WithBot.add_bot, ← WithBot.coe_add] at h
          exact absurd h.symm WithBot.coe_ne_bot
        | coe y' =>
          rw [← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_inj] at h
          have hx := WithBot.coe_le_coe.1 ha
          have hy := WithBot.coe_le_coe.1 hb
          refine ⟨WithBot.coe_inj.2 (le_antisymm hx (not_lt.1 fun hlt => ?_)),
            WithBot.coe_inj.2 (le_antisymm hy (not_lt.1 fun hlt => ?_))⟩
          · have := add_lt_add_of_lt_of_le hlt hy
            rw [h] at this
            exact lt_irrefl _ this
          · have := add_lt_add_of_le_of_lt hx hlt
            rw [h] at this
            exact lt_irrefl _ this

end NatOrdinal

end

end B0192
