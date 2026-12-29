module

public import B0180.Algorithm.Fiber

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

variable {α : Type*} [LinearOrder α] {n Q base m N T : ℕ} {ok : ℕ → Prop}
variable {point : ℕ → Fin n} {key : ℕ → α} {F : State → Prop}

def oldEntry : Term := .get 24 (.var 51)

def saveIndex : Command := .put 24 (.var 51) (.var 120 + 1)

def offerIndex (cmp : Command) : Command :=
  .cond oldEntry (.seq cmp (.cond (.var 74) saveIndex .skip)) saveIndex

def Offered (F : State → Prop) (ok : ℕ → Prop) (point : ℕ → Fin n) (key : ℕ → α)
    (m : ℕ) (σ : State) : Prop :=
  F σ ∧ FiberTable ok point key m σ ∧ σ.arrays 1 120 = m ∧
    σ.arrays 1 51 = (point m).1 ∧ ok m

def NextEntry (F : State → Prop) (ok : ℕ → Prop) (point : ℕ → Fin n) (key : ℕ → α)
    (m : ℕ) (σ : State) : Prop :=
  Offered F ok point key m σ ∧ ∀ j < m, σ.arrays 26 (point m).1 = ((j + 1 : ℕ) : ℤ) →
    key j ≤ key m

theorem triple_saveIndex (ha : ArrayStable F 24) (hn : n ≤ Q) (hm : m < Q) :
    Triple Q base saveIndex (NextEntry F ok point key m)
      (fun σ => F σ ∧ FiberTable ok point key (m + 1) σ) 100 := by
  refine (Triple.put fun σ h => ?_).mono (fun _ h => h) (fun _ h => h)
    (by simp [Expression.length])
  obtain ⟨⟨hf, ht, h120, h51, hp⟩, hle⟩ := h
  rw [Term.val_var, h51, emod_nat ((point m).2.trans_le hn),
    Term.val_add_nat (Term.val_var_nat h120) (Term.val_ofNat 1) hm]
  exact ⟨ha σ _ _ hf, ht.replace hp hle⟩

theorem triple_offerIndex {cmp : Command} {Z : State → Prop}
    (ha : ArrayStable F 24) (hn : n ≤ Q) (hm : m < Q)
    (hv : cmp.writesVar 120 = false) (hp : cmp.writesVar 51 = false)
    (hs : cmp.writesArray 24 = false)
    (hc : ∀ j < m, Triple Q base cmp
      (fun σ => F σ ∧ Z σ ∧ oldEntry.val Q base σ = ((j + 1 : ℕ) : ℤ))
      (fun σ => F σ ∧ IsFlag (σ.arrays 1 74) (key j < key m)) T) :
    Triple Q base (offerIndex cmp) (fun σ => Offered F ok point key m σ ∧ Z σ)
      (fun σ => F σ ∧ FiberTable ok point key (m + 1) σ) (T + 150) := by
  have save := triple_saveIndex (base := base) (ok := ok) (point := point) (key := key) ha hn hm
  intro σ h
  obtain ⟨h0, hz⟩ := h
  obtain ⟨hf, ht, h120, h51, hm'⟩ := h0
  have e : oldEntry.val Q base σ = σ.arrays 26 (point m).1 :=
    Term.val_get_nat 24 (Term.val_var_nat h51) ((point m).2.trans_le hn)
  unfold offerIndex
  rw [Command.exec_cond, Command.cost_cond]
  rcases ht (point m) with ⟨he, -⟩ | ⟨j, hj, he, -, -⟩
  · have hno : ¬oldEntry.val Q base σ ≠ 0 := not_not.2 (e.trans he)
    rw [ite_eq_right hno, ite_eq_right hno]
    obtain ⟨hpost, hcost⟩ := save σ ⟨⟨hf, ht, h120, h51, hm'⟩, fun k _ hk => by omega⟩
    exact ⟨hpost, by simp only [oldEntry, Term.toExpression_get, Term.toExpression_var,
      Expression.length, length_systemCell]; omega⟩
  · have hyes : oldEntry.val Q base σ ≠ 0 := by rw [e, he]; omega
    rw [ite_eq_left hyes, ite_eq_left hyes, Command.exec_seq, Command.cost_seq,
      Command.exec_cond, Command.cost_cond]
    obtain ⟨⟨hf', hflag⟩, hcost⟩ := hc j hj σ ⟨hf, hz, e.trans he⟩
    let τ := cmp.exec Q base σ
    have ea : τ.arrays 26 = σ.arrays 26 := Command.exec_array_eq cmp 24 hs σ
    have ht' : FiberTable ok point key m τ := fun p => by rw [ea]; exact ht p
    have he' : τ.arrays 26 (point m).1 = ((j + 1 : ℕ) : ℤ) := by rw [ea, he]
    by_cases hlt : key j < key m
    · have hne : (Term.var 74).val Q base τ ≠ 0 := hflag.ne_zero_iff.2 hlt
      rw [ite_eq_left hne, ite_eq_left hne]
      have hnext : NextEntry F ok point key m τ := by
        refine ⟨⟨hf', ht', (Command.exec_var_eq cmp 120 hv σ).trans h120,
          (Command.exec_var_eq cmp 51 hp σ).trans h51, hm'⟩, fun k _ hk => ?_⟩
        rw [show k = j by omega]
        exact hlt.le
      obtain ⟨hpost, hcost'⟩ := save τ hnext
      refine ⟨hpost, ?_⟩
      simp only [oldEntry, Term.toExpression_get, Term.toExpression_var,
        Expression.length, length_systemCell]
      unfold τ at hcost'
      omega
    · have hz' : ¬(Term.var 74).val Q base τ ≠ 0 := not_not.2 (hflag.2 hlt)
      rw [ite_eq_right hz', ite_eq_right hz']
      refine ⟨⟨hf', ht'.keep he' (le_of_not_gt hlt)⟩, ?_⟩
      simp only [oldEntry, Term.toExpression_get, Term.toExpression_var,
        Expression.length, length_systemCell, Command.cost]
      omega

end B0180.Ram
