module

public import B0180.Algorithm.AnswerStep
import Mathlib.Tactic.Linarith

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

variable {d n Q base j K m T : ℕ} [NeZero d] {s : Fin d → Equiv.Perm (Fin n)}
variable {x : Fin n} {F : State → Prop} {body : Command}

def answerLoop (body : Command) :=
  Command.loop 128 (inputDim * inputSize) (answerStep body)

theorem triple_answerStep (hf : AnswerFrame s K j x F) (hx : x ∈ cent s K j)
    (hp : AnswerSpec body s K j x Q base T F) (hv : body.writesVar 128 = false)
    (ha : body.writesArray 29 = false) (hb : Sizes d n Q base) (hm : m < d * n) :
    Triple Q base (answerStep body)
      (fun σ => ∃ τ, (F τ ∧ AnswersBelow s K j x m τ) ∧ σ = τ.write 1 128 m)
      (fun σ => F σ ∧ AnswersBelow s K j x (m + 1) σ) (T + 170) := by
  rintro _ ⟨τ, ⟨ht, old⟩, rfl⟩
  let σ := τ.write 1 128 m
  have he : σ.arrays 1 128 = m := write_var_self _ _ _
  have hs : F σ := hf.index τ _ ht
  have hn : 0 < n := by have := x.2; omega
  let p : Fin n := ⟨m % n, Nat.mod_lt m hn⟩
  let a : Fin d := ⟨m / n, (Nat.div_lt_iff_lt_mul hn).2 hm⟩
  have e : a.1 * n + p.1 = m := by
    change m / n * n + m % n = m
    rw [Nat.mul_comm, Nat.div_add_mod]
  have hpre : AnswersBelow s K j x m σ := by
    intro i q h
    unfold σ
    rw [State.write_arrays, ite_eq_right (by omega)]
    exact old i q h
  have hsize := val_inputSize (hf.data σ hs).1.1.input.1 hb
  have hrem := val_emod_nat (Term.val_var_nat he) hsize hn
  have hmQ := (Nat.mod_lt m hn).trans (show n < Q by have := hb.q; omega)
  have hc : (Term.get 8 (.var 128 % inputSize)).val Q base σ ≠ 0 ↔ Covered s K j x.1 p := by
    rw [Term.val_get_nat 8 hrem hmQ]
    exact ((hf.coverage σ hs).1 p).ne_zero_iff
  have ht' : (Term.get 24 (.var 128 % inputSize)).val Q base σ ≠ 0 ↔
      p ∈ EC s x (scl K j) := by
    rw [Term.val_get_nat 24 hrem hmQ]
    exact (hf.region σ hs).ne_zero_iff hx p
  rw [answerStep, Command.exec_cond, Command.cost_cond]
  by_cases hcov : Covered s K j x.1 p
  · rw [ite_eq_left (hc.2 hcov), ite_eq_left (hc.2 hcov)]
    exact ⟨⟨hs, hpre.miss a p e (fun h => h.2 hcov)⟩,
      by simp [inputSize, Command.cost, Expression.length]⟩
  · rw [ite_eq_right (mt hc.1 hcov), ite_eq_right (mt hc.1 hcov),
      Command.exec_cond, Command.cost_cond]
    by_cases hmem : p ∈ EC s x (scl K j)
    · rw [ite_eq_left (ht'.2 hmem), ite_eq_left (ht'.2 hmem)]
      obtain ⟨hpost, hcost⟩ := triple_answerHit hf hp hv ha hb a p e
        (mem_PB_iff_uncovered.2 ⟨hmem, hcov⟩) σ ⟨⟨hs, hpre⟩, he⟩
      refine ⟨hpost, ?_⟩
      simp only [inputSize, Term.toExpression_get, Term.toExpression_mod,
        Term.toExpression_var, Term.toExpression_input, Term.toExpression_ofNat,
        Expression.length, length_systemCell, length_divisorExpression]
      unfold σ at hcost
      omega
    · rw [ite_eq_right (mt ht'.1 hmem), ite_eq_right (mt ht'.1 hmem)]
      exact ⟨⟨hs, hpre.miss a p e (fun h => hmem h.1)⟩,
        by simp [inputSize, Command.cost, Expression.length]⟩

theorem triple_answerLoop (hf : AnswerFrame s K j x F) (hj : j ≤ K) (hx : x ∈ cent s K j)
    (hp : AnswerSpec body s K j x Q base T F) (hv : body.writesVar 128 = false)
    (ha : body.writesArray 29 = false) (hb : Sizes d n Q base) :
    Triple Q base (answerLoop body) (fun σ => F σ ∧ Answers s K j x.1 σ)
      (fun σ => BlockOutput s K j x σ ∧ Coverage s K j x.1 σ) (100 + d * n * (T + 220)) := by
  let I := fun m σ => F σ ∧ AnswersBelow s K j x m σ
  have hN : ∀ σ, F σ → (inputDim * inputSize).val Q base σ = ((d * n : ℕ) : ℤ) := by
    intro σ h
    have hin := (hf.data σ h).1.1.input.1
    exact Term.val_mul_nat (val_inputDim hin hb) (val_inputSize hin hb) (by have := hb.dn_le; omega)
  refine (Triple.loop (I := I) (N := d * n) (T := T + 170)
    (fun σ h => by rw [hN σ h.1, Int.toNat_natCast])
    (fun σ h => ⟨h.1, fun a p hp => h.2 a p (hp.elim id fun h' =>
      absurd h'.2 (Nat.not_lt_zero _))⟩)
    (fun _ hm => triple_answerStep hf hx hp hv ha hb hm)).mono (fun _ h => h)
    (fun σ h => ⟨⟨⟨⟨hf.data σ h.1, hf.center σ h.1⟩, hf.region σ h.1⟩, ?_⟩, hf.coverage σ h.1⟩) ?_
  · intro a p hc
    exact h.2 a p (((covered_succ_of_cent hj hx).1 hc).imp_right
      fun hm => ⟨hm, index_lt a.2 p.2⟩)
  · simp only [inputDim, inputSize, Term.toExpression_mul, Term.toExpression_input,
      Term.toExpression_ofNat, Expression.length, length_systemCell, length_wrapExpression]
    have := Nat.mul_le_mul_left (d * n) (show 47 + (T + 170) ≤ T + 220 by omega)
    omega

end B0180.Ram
