module

public import B0179.Machine.Control

@[expose] public noncomputable section

namespace B0179.Program

open B0177

open Loop (Store)
open Function

def loopRegister : Program → ℕ
  | loop i _ => i
  | _ => 0

def answer (c : Program) (s : Store) : Fin 2 := if s c.loopRegister = 0 then 0 else 1

def modify (c : Program) (b : Fin 2) (s : Store) (j : ℕ) := (c.change b j).apply (s j)

theorem value_eq (l : Label) (t : ℕ) (x : ℝ) :
    l.factor 32 * (32 ^ t * x) + l.increment * 32 ^ (t + 1) = 32 ^ (t + 1) * value x l := by
  cases l <;> simp only [Label.factor, Label.increment, value, pow_succ] <;> ring

variable (p : Program) (m : ℕ)

abbrev execution (j : ℕ) := p.machine.config (p.machine.initial m) j

structure Reached (t : ℕ) (k : List Program) (s : Store) (x : ℝ) : Prop where
  running : ∀ j < t, (p.machine.test (p.execution m j).1).isSome
  state : p.execution m t = (p.encode (some k), p.registers s t)
  output : p.machine.output 32 (p.machine.initial m) t = 32 ^ t * x

variable {p m} {t : ℕ} {k : List Program} {s : Store} {x : ℝ} {c : Program}

theorem Reached.step (h : p.Reached m t (c :: k) s x)
    (hc : c :: k ∈ p.nodes []) (hw : c.width ≤ p.timer) :
    p.Reached m (t + 1) (c.next (c.answer s) k) (c.modify (c.answer s) s) (value x c.label) := by
  have hd : p.decode (p.encode (some (c :: k))) = some (c :: k) :=
    p.decode_encode (by simp [states, hc])
  have hi : c.loopRegister < p.timer := by
    have hu : 0 < p.timer := by unfold timer; omega
    cases c <;> simp only [loopRegister, width] at * <;> omega
  have ht : p.machine.test (p.execution m t).1 = some (p.index c.loopRegister) := by
    rw [h.state]
    change p.test (p.decode (p.encode (some (c :: k)))) = _
    rw [hd]
    cases c <;> rfl
  have he : p.machine.edgeAt (p.machine.initial m) t =
      p.instruction (c.answer s) (some (c :: k)) := by
    have hb : p.machine.branch (p.index c.loopRegister) (p.execution m t).2 = c.answer s := by
      rw [h.state]
      change (if p.registers s t (p.index c.loopRegister) = 0 then 0 else 1) = c.answer s
      rw [registers_index _ _ _ _ hi]
      rfl
    unfold Machine.edgeAt
    rw [ht]
    change p.instruction (p.machine.branch (p.index c.loopRegister) (p.execution m t).2)
      (p.decode (p.execution m t).1) = _
    rw [hb, h.state, hd]
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | rfl
    · exact h.running j hj'
    · rw [ht]; rfl
  · unfold execution
    have hst := h.state
    unfold execution at hst
    rw [p.machine.config_succ_of_test ht, he, hst]
    refine Prod.ext rfl ?_
    funext j
    change (if j.val = p.timer then Shift.up else c.change (c.answer s) j.val).apply
        (p.registers s t j) = p.registers (c.modify (c.answer s) s) (t + 1) j
    unfold registers modify
    split <;> rfl
  · rw [Machine.output, h.output, he]
    exact value_eq _ _ _

theorem Reached.exec {u : Store} {y : ℝ} (he : c.Exec s u x y)
    (h : p.Reached m t (c :: k) s x) (hc : c.nodes k ⊆ p.nodes []) (hw : c.width ≤ p.timer) :
    ∃ t', p.Reached m t' k u y := by
  induction he generalizing t k with
  | emit s x l =>
    exact ⟨_, h.step (hc (mem_nodes _ _)) hw⟩
  | inc s x i =>
    have H := h.step (hc (mem_nodes _ _)) hw
    have hu : (inc i).modify ((inc i).answer s) s = update s i (s i + 1) := by
      funext j
      by_cases hj : j = i <;> simp [modify, change, hj, Shift.apply]
    rw [hu] at H
    exact ⟨_, H⟩
  | @seq a b s v u x z y _ _ ih₁ ih₂ =>
    have H := h.step (hc (mem_nodes _ _)) hw
    simp only [width, max_le_iff] at hw
    simp only [nodes, Finset.insert_subset_iff, Finset.union_subset_iff] at hc
    obtain ⟨j, hj⟩ := ih₁ (k := b :: k) (t := t + 1) H hc.2.1 hw.1
    exact ih₂ hj hc.2.2 hw.2
  | @stop i d s x hz =>
    have H := h.step (hc (mem_nodes _ _)) hw
    have h₀ : (loop i d).answer s = 0 := by simp [answer, loopRegister, hz]
    have hu : (loop i d).modify 0 s = s := by funext j; simp [modify, change, Shift.apply]
    rw [h₀, hu] at H
    exact ⟨_, H⟩
  | @step i d s v u x z y hp _ _ ih₁ ih₂ =>
    have H := h.step (hc (mem_nodes _ _)) hw
    have h₁ : (loop i d).answer s = 1 := by simp [answer, loopRegister, hp.ne']
    have hu : (loop i d).modify 1 s = update s i (s i - 1) := by
      funext j
      by_cases hj : j = i <;> simp [modify, change, hj, Shift.apply]
    rw [h₁, hu] at H
    have hd : d.nodes (loop i d :: k) ⊆ p.nodes [] :=
      Finset.Subset.trans (Finset.subset_insert _ _) hc
    obtain ⟨j, hj⟩ := ih₁ (k := loop i d :: k) (t := t + 1) H hd
      ((le_max_right _ _).trans hw)
    exact ih₂ hj hc hw

end B0179.Program
