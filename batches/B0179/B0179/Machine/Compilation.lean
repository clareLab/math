module

public import B0179.Machine.Simulation

@[expose] public noncomputable section

namespace B0179.Program

open B0177

open Loop (Store)
open Function

variable {p : Program} {m t j T : ℕ} {s : Store}

theorem countdown_step (h : p.execution m t = (p.encode (some []), p.registers s j)) :
    (p.machine.test (p.execution m t).1).isSome ∧
    (p.machine.edgeAt (p.machine.initial m) t).label =
      (if j = 0 then Label.plain else Label.divide) ∧
    p.execution m (t + 1) =
      (if j = 0 then p.encode none else p.encode (some []), p.registers s (j - 1)) := by
  have hd : p.decode (p.encode (some [])) = some [] := p.decode_encode (by simp [states])
  have ht : p.machine.test (p.execution m t).1 = some (Fin.last p.timer) := by
    rw [h]
    change p.test (p.decode (p.encode (some []))) = _
    rw [hd]; rfl
  have he : p.machine.edgeAt (p.machine.initial m) t =
      p.instruction (if j = 0 then 0 else 1) (some []) := by
    unfold Machine.edgeAt
    rw [ht]
    change p.instruction (p.machine.branch (Fin.last p.timer) (p.execution m t).2)
      (p.decode (p.execution m t).1) = _
    rw [h, hd]
    change p.instruction (if p.registers s j (Fin.last p.timer) = 0 then 0 else 1) _ = _
    rw [registers_last]
  refine ⟨by rw [ht]; rfl, ?_, ?_⟩
  · rw [he]; by_cases hj : j = 0 <;> simp [hj, instruction]
  · unfold execution at h ⊢
    rw [p.machine.config_succ_of_test ht, he, h]
    by_cases hj : j = 0
    · subst j; rfl
    · simp only [hj, ↓reduceIte]
      refine Prod.ext rfl ?_
      funext i
      change Fin (p.timer + 1) at i
      change (if i = Fin.last p.timer then Shift.down else Shift.stay).apply
        (p.registers s j i) = p.registers s (j - 1) i
      by_cases hi : i = Fin.last p.timer
      · simp [hi, registers_last, Shift.apply]
      · have hi' : i.val ≠ p.timer := fun he => hi (Fin.ext he)
        simp [hi, registers, hi', Shift.apply]

theorem countdown (h : p.execution m T = (p.encode (some []), p.registers s T)) :
    ∀ j ≤ T, p.execution m (T + j) = (p.encode (some []), p.registers s (T - j)) := by
  intro j hj
  induction j with
  | zero => simpa using h
  | succ j ih =>
    have H := (countdown_step (ih (by omega))).2.2
    simpa only [show T - j ≠ 0 by omega, ↓reduceIte, Nat.sub_sub, Nat.add_assoc] using H

theorem registers_eq {s : Store} (hs : s 0 = m)
    (hz : ∀ i, 0 < i → i < p.width → s i = 0) (t : ℕ) :
    p.registers s t = p.registers (Counter.input m) t := by
  funext i
  have hi := i.isLt
  unfold registers
  split
  · rfl
  · by_cases hi₀ : i.val = 0
    · simp [hi₀, hs, Counter.input]
    · have hlt : i.val < p.width := by unfold timer at *; omega
      simp [hz i.val (by omega) hlt, Counter.input, hi₀]

theorem computes {β : ℝ} (he : p.Exec (Counter.input m) s 0 β) (hs : s 0 = m)
    (hz : ∀ i, 0 < i → i < p.width → s i = 0) : ∃ T, p.machine.Computes m T β := by
  have hi : p.Reached m 0 [p] (Counter.input m) 0 :=
    ⟨by intros; omega, by rw [registers_initial]; rfl, by rw [mul_zero]; rfl⟩
  obtain ⟨T, ht⟩ := Reached.exec he hi (Finset.Subset.refl _) (le_max_right _ _)
  have st := ht.state
  rw [registers_eq hs hz] at st
  have hc := countdown st
  have hend := hc T le_rfl
  rw [Nat.sub_self] at hend
  obtain ⟨_, hl, he'⟩ := countdown_step hend
  simp only [↓reduceIte, Nat.zero_sub, registers_initial] at he' hl
  refine ⟨T, ⟨?_, ?_⟩, he', ht.output, ?_, ?_, hl⟩
  · intro j hj
    by_cases hj' : j < T
    · exact ht.running j hj'
    · have H := (countdown_step (hc (j - T) (by omega))).1
      rwa [show T + (j - T) = j by omega] at H
  · change (p.machine.test (p.execution m (T + T + 1)).1) = none
    rw [he']
    change p.test (p.decode (p.encode none)) = none
    rw [decode_encode _ (by simp [states])]; rfl
  · intro j hj i
    change (p.execution m (T + (T - j))).2 i ≤ _
    rw [hc _ (by omega), Nat.sub_sub_self hj]
    change Fin (p.timer + 1) at i
    change p.registers (Counter.input m) j i ≤ _
    unfold registers Counter.input
    split
    · omega
    · by_cases h : i.val = 0 <;> simp [h]
  · intro j hj
    have H := (countdown_step (hc (T - (j + 1)) (by omega))).2.1
    simpa only [Nat.sub_sub_self hj, Nat.succ_ne_zero, ↓reduceIte] using H

open RankProfile

theorem exists_machine {α : ℝ} (h : UpperSemicomputable α) (hu : α ≤ 1) :
    ∃ (M : Machine) (β : ℕ → ℝ), 0 < M.counters ∧ M.WellFormed ∧
      (∀ m, ∃ T, M.Computes m T (β m)) ∧ (∀ m, α ≤ 2 * β m) ∧ (∀ m, β m ≤ 1) ∧
      ∀ ε : ℝ, 0 < ε → ∃ m, 2 * β m < α + ε := by
  obtain ⟨c, β, hc, h₁, h₂, h₃⟩ := exists_program h hu
  refine ⟨c.machine, β, Nat.succ_pos _, c.wellFormed, fun m => ?_, h₁, h₂, h₃⟩
  obtain ⟨s, he, hs, hz⟩ := hc m
  exact computes he hs hz

end B0179.Program
