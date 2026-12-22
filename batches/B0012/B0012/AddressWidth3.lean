module

public import B0012.Game

@[expose] public section

namespace B0012.Address
open Statements Finset

variable {A J : Type}

def Width3Definable (P : (A → Bool) → Prop) : Prop :=
  ∀ tag : A → ℕ, ∃ f : CNF, Width f 3 ∧
    (∀ c ∈ f, ∀ l ∈ c, ∃ a, tag a = l.1) ∧
    ∀ v, eval f v = true ↔ P (v ∘ tag)

theorem definable_lit (x : A) (s : Bool) : Width3Definable fun a => a x = s := by
  intro tag
  refine ⟨[[(tag x, s)]], ?_, ?_, ?_⟩
  · simp [Width]
  · intro c hc l hl
    obtain rfl := List.mem_singleton.mp hc
    obtain rfl := List.mem_singleton.mp hl
    exact ⟨x, rfl⟩
  simp [eval]

theorem definable_or2 (x y : A) (s t : Bool) : Width3Definable fun a => a x = s ∨ a y = t := by
  intro tag
  refine ⟨[[(tag x, s), (tag y, t)]], ?_, ?_, ?_⟩
  · simp [Width]
  · intro c hc l hl
    obtain rfl := List.mem_singleton.mp hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl|rfl
    · exact ⟨x, rfl⟩
    exact ⟨y, rfl⟩
  simp [eval]

theorem definable_or3 (x y z : A) (s t u : Bool) :
    Width3Definable fun a => a x = s ∨ a y = t ∨ a z = u := by
  intro tag
  refine ⟨[[(tag x, s), (tag y, t), (tag z, u)]], ?_, ?_, ?_⟩
  · simp [Width]
  · intro c hc l hl
    obtain rfl := List.mem_singleton.mp hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl|rfl|rfl
    · exact ⟨x, rfl⟩
    · exact ⟨y, rfl⟩
    exact ⟨z, rfl⟩
  simp [eval]

theorem Width3Definable.and {P Q : (A → Bool) → Prop} (p : Width3Definable P)
    (q : Width3Definable Q) :
    Width3Definable fun a => P a ∧ Q a := by
  intro tag
  obtain ⟨f, wf, if', hf⟩ := p tag
  obtain ⟨g, wg, ig, hg⟩ := q tag
  refine ⟨f ++ g, fun c h => (List.mem_append.mp h).elim (wf c) (wg c),
    fun c h => (List.mem_append.mp h).elim (if' c) (ig c), fun v => ?_⟩
  dsimp only
  rw [← hf, ← hg]
  simp [eval]

theorem definable_forall [Fintype J] {P : (A → Bool) → J → Prop}
    (h : ∀ i, Width3Definable fun a => P a i) : Width3Definable fun a => ∀ i, P a i := by
  classical
  have build (s : Finset J) : Width3Definable fun a => ∀ i ∈ s, P a i := by
    induction s using Finset.induction_on with
    | empty => exact fun tag => ⟨[], by simp [Width], by simp, by simp [eval]⟩
    | insert i s _ ih =>
      simpa only [Finset.forall_mem_insert] using (h i).and ih
  simpa only [mem_univ, true_implies] using build univ

theorem reach {m : ℕ} {b : Fin m → Bool} {c : Fin (m+1) → Bool}
    (first : c 0 = true) (last : c (Fin.last m) = false)
    (step : ∀ i : Fin m, c i.castSucc = false ∨ b i = true ∨ c i.succ = true) :
    ∃ i, b i = true := by
  by_contra! no
  have all (i : ℕ) (hi : i ≤ m) : c ⟨i, by omega⟩ = true := by
    induction i with
    | zero => exact first
    | succ i ih =>
      let j : Fin m := ⟨i, hi⟩
      have prev : c j.castSucc = true := ih (by omega)
      exact ((step j).resolve_left (by simp [prev])).resolve_left (by simp [no])
  exact Bool.false_ne_true (last.symm.trans (all m le_rfl))

end B0012.Address
