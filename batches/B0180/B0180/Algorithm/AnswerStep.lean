module

public import B0180.Algorithm.Block
public import B0180.Cover.BlockMap

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

variable {d n Q base j K m T : ℕ} [NeZero d] {s : Fin d → Equiv.Perm (Fin n)}
variable {x : Fin n} {F : State → Prop} {body : Command}

def AnswersBelow (s : Fin d → Equiv.Perm (Fin n)) (K j : ℕ) (x : Fin n) (m : ℕ)
    (σ : State) : Prop :=
  ∀ (i : Fin d) (p : Fin n), Covered s K j x.1 p ∨
    (p ∈ EC s x (scl K j) ∧ i.1 * n + p.1 < m) →
      σ.arrays 31 (i.1 * n + p.1) = ((coverMap s K i p).1 : ℤ)

theorem AnswersBelow.miss {σ : State} (h : AnswersBelow s K j x m σ)
    (a : Fin d) (q : Fin n) (he : a.1 * n + q.1 = m)
    (hn : ¬ (q ∈ EC s x (scl K j) ∧ ¬ Covered s K j x.1 q)) :
    AnswersBelow s K j x (m + 1) σ := by
  intro i p hp
  apply h
  rcases hp with h | ⟨hp, hi⟩
  · exact Or.inl h
  rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
  · exact Or.inr ⟨hp, hi⟩
  have ep : p = q := Fin.ext (index_injective p.2 q.2 (hi.trans he.symm)).2
  subst p
  exact Or.inl (not_not.1 (fun h => hn ⟨hp, h⟩))

theorem AnswersBelow.save {σ : State} (h : AnswersBelow s K j x m σ)
    (a : Fin d) (q : Fin n) (he : a.1 * n + q.1 = m) :
    AnswersBelow s K j x (m + 1) (σ.write 31 m (coverMap s K a q).1) := by
  intro i p hp
  rw [State.write_arrays]
  by_cases hi : i.1 * n + p.1 = m
  · rw [ite_eq_left ⟨rfl, hi⟩]
    obtain ⟨e1, e2⟩ := index_injective p.2 q.2 (hi.trans he.symm)
    rw [Fin.ext e1, Fin.ext e2]
  · rw [ite_eq_right (fun hs => hi hs.2)]
    exact h i p (hp.imp_right fun h' => ⟨h'.1, by have := h'.2; omega⟩)

structure AnswerFrame (s : Fin d → Equiv.Perm (Fin n)) (K j : ℕ) (x : Fin n)
    (F : State → Prop) : Prop where
  data : ∀ σ, F σ → ScaleData s K j σ
  center : ∀ σ, F σ → σ.arrays 1 50 = x.1
  region : ∀ σ, F σ → RegionTable s x (scl K j) σ
  coverage : ∀ σ, F σ → Coverage s K j x.1 σ
  index : VarStable F 128
  answers : ArrayStable F 29

def AnswerSpec (body : Command) (s : Fin d → Equiv.Perm (Fin n)) (K j : ℕ) (x : Fin n)
    (Q base T : ℕ) (F : State → Prop) : Prop :=
  ∀ (a : Fin d) (p : Fin n), p ∈ PB s K (j, x) → Triple Q base body
    (fun σ => F σ ∧ σ.arrays 1 128 = ((a.1 * n + p.1 : ℕ) : ℤ))
    (fun σ => F σ ∧ σ.arrays 1 51 = (coverMap s K a p).1) T

def saveAnswer := Command.put 29 (.var 128) (.var 51)

def answerStep (body : Command) :=
  Command.cond (.get 8 (.var 128 % inputSize)) .skip
    (.cond (.get 24 (.var 128 % inputSize)) (.seq body saveAnswer) .skip)

theorem triple_answerHit (hf : AnswerFrame s K j x F)
    (hp : AnswerSpec body s K j x Q base T F) (hv : body.writesVar 128 = false)
    (ha : body.writesArray 29 = false) (hb : Sizes d n Q base)
    (a : Fin d) (p : Fin n) (he : a.1 * n + p.1 = m) (hm : p ∈ PB s K (j, x)) :
    Triple Q base (.seq body saveAnswer)
      (fun σ => (F σ ∧ AnswersBelow s K j x m σ) ∧ σ.arrays 1 128 = m)
      (fun σ => F σ ∧ AnswersBelow s K j x (m + 1) σ) (T + 30) := by
  rintro σ ⟨⟨hs, old⟩, h128⟩
  obtain ⟨⟨hs', hval⟩, hc⟩ := hp a p hm σ ⟨hs, by rw [he, h128]⟩
  let τ := body.exec Q base σ
  have ho : AnswersBelow s K j x m τ := fun i y h =>
    (congrFun (Command.exec_array_eq body 29 ha σ) _).trans (old i y h)
  have he' : τ.arrays 1 128 = m := (Command.exec_var_eq body 128 hv σ).trans h128
  have hmQ : m < Q := by have := hb.dn_le; have := index_lt a.2 p.2; omega
  rw [Command.exec_seq, Command.cost_seq, saveAnswer, Command.exec_put,
    Term.val_var, he', emod_nat hmQ, Term.val_var, hval]
  exact ⟨⟨hf.answers τ _ _ hs', ho.save a p he⟩,
    Nat.add_le_add hc (by simp [Command.cost, Expression.length])⟩

end B0180.Ram
