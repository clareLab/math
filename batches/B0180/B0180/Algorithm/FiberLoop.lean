module

public import B0180.Algorithm.FiberStep

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

variable {α : Type*} [LinearOrder α] {n Q base N S T : ℕ} {ok : ℕ → Prop}
variable {point : ℕ → Fin n} {key : ℕ → α} {F : State → Prop} {Z : ℕ → State → Prop}

def clearIndices : Command := .loop 120 inputSize (.put 24 (.var 120) 0)

def fiberCommand (test cmp : Command) :=
  Command.seq clearIndices (.loop 120 (.var 119)
    (.seq test (.cond (.var 75) (offerIndex cmp) .skip)))

def fiberCost (n N S T : ℕ) := 50 + n * 100 + (50 + N * (S + T + 220))

theorem triple_clearIndices (ha : ArrayStable F 24) (hv : VarStable F 120)
    (hs : ∀ σ, F σ → inputSize.val Q base σ = n) (hn : n ≤ Q) :
    Triple Q base clearIndices F (fun σ => F σ ∧ FiberTable ok point key 0 σ)
      (50 + n * 100) := by
  refine (Triple.loop (N := n) (T := 30)
    (I := fun m σ => F σ ∧ ∀ j < m, σ.arrays 26 j = 0)
    (fun σ h => by rw [hs σ h, Int.toNat_natCast])
    (fun σ h => ⟨h, fun j hj => absurd hj (Nat.not_lt_zero _)⟩) fun m hm => ?_).mono
    (fun _ h => h) (fun _ h => ⟨h.1, fun p => Or.inl ⟨h.2 _ p.2,
      fun j hj => absurd hj (Nat.not_lt_zero _)⟩⟩) ?_
  · refine (Triple.put fun σ h => ?_).mono (fun _ h => h) (fun _ h => h)
      (by simp [Expression.length])
    obtain ⟨τ, ⟨hf, he⟩, rfl⟩ := h
    rw [Term.val_var, write_var_self, emod_nat (hm.trans_le hn)]
    refine ⟨ha _ _ _ (hv τ _ hf), fun j hj => ?_⟩
    rw [State.write_arrays]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · rw [ite_eq_right (by omega), State.write_arrays, ite_eq_right (by omega)]
      exact he _ hj
    · rw [ite_eq_left ⟨rfl, rfl⟩]; rfl
  · simp only [inputSize, Term.toExpression_input, Term.toExpression_ofNat,
      Expression.length, length_systemCell]
    omega

theorem triple_fibers {test cmp : Command}
    (ha : ArrayStable F 24) (hv : VarStable F 120)
    (hs : ∀ σ, F σ → inputSize.val Q base σ = n) (hn : n ≤ Q)
    (hN : ∀ σ, F σ → σ.arrays 1 119 = N) (hnQ : N ≤ Q)
    (htv : test.writesVar 120 = false) (hta : test.writesArray 24 = false)
    (hcv : cmp.writesVar 120 = false) (hcp : cmp.writesVar 51 = false)
    (hca : cmp.writesArray 24 = false)
    (ht : ∀ m < N, Triple Q base test (fun σ => F σ ∧ σ.arrays 1 120 = m)
      (fun σ => F σ ∧ Z m σ ∧ σ.arrays 1 51 = (point m).1 ∧ IsFlag (σ.arrays 1 75) (ok m)) S)
    (hc : ∀ m < N, ∀ j < m, Triple Q base cmp
      (fun σ => F σ ∧ Z m σ ∧ oldEntry.val Q base σ = ((j + 1 : ℕ) : ℤ))
      (fun σ => F σ ∧ IsFlag (σ.arrays 1 74) (key j < key m)) T) :
    Triple Q base (fiberCommand test cmp) F (fun σ => F σ ∧ FiberTable ok point key N σ)
      (fiberCost n N S T) := by
  let I := fun m σ => F σ ∧ FiberTable ok point key m σ
  have init := triple_clearIndices (ok := ok) (point := point) (key := key) ha hv hs hn
  have step : ∀ m < N, Triple Q base (.seq test (.cond (.var 75) (offerIndex cmp) .skip))
      (fun σ => ∃ τ, I m τ ∧ σ = τ.write 1 120 m) (I (m + 1)) (S + T + 170) := by
    intro m hm
    let G := fun σ => I m σ ∧ Z m σ ∧ σ.arrays 1 120 = m ∧
      σ.arrays 1 51 = (point m).1 ∧ IsFlag (σ.arrays 1 75) (ok m)
    have run : Triple Q base test (fun σ => ∃ τ, I m τ ∧ σ = τ.write 1 120 m) G S := by
      rintro _ ⟨τ, ⟨hf, htab⟩, rfl⟩
      obtain ⟨⟨hf', hz, hp, hfl⟩, hcost⟩ := ht m hm (τ.write 1 120 m)
        ⟨hv τ _ hf, write_var_self _ _ _⟩
      refine ⟨⟨⟨hf', fun p => ?_⟩, hz, ?_, hp, hfl⟩, hcost⟩
      · rw [Command.exec_array_eq test 24 hta, State.write_arrays, ite_eq_right (by omega)]
        exact htab p
      · rw [Command.exec_var_eq test 120 htv, write_var_self]
    have offer := triple_offerIndex (ok := ok) (point := point)
      ha hn (hm.trans_le hnQ) hcv hcp hca (hc m hm)
    have hit : Triple Q base (offerIndex cmp)
        (fun σ => G σ ∧ (Term.var 75).val Q base σ ≠ 0) (I (m + 1)) (T + 150) := by
      refine offer.mono (fun σ h => ?_) (fun _ h => h) le_rfl
      obtain ⟨⟨⟨hf, htable⟩, hz, he, hp, hfl⟩, hv'⟩ := h
      exact ⟨⟨hf, htable, he, hp, hfl.ne_zero_iff.1 hv'⟩, hz⟩
    have miss : Triple Q base .skip
        (fun σ => G σ ∧ (Term.var 75).val Q base σ = 0) (I (m + 1)) 0 := by
      rintro σ ⟨⟨⟨hf, htable⟩, -, -, -, hfl⟩, hv'⟩
      exact ⟨⟨hf, htable.miss (hfl.eq_zero_iff.1 hv')⟩, le_rfl⟩
    exact (run.seq (Triple.cond hit miss)).mono (fun _ h => h) (fun _ h => h)
      (by simp [Expression.length]; omega)
  have loop := Triple.loop (I := I) (P := I 0) (k := 120) (e := .var 119)
    (fun σ h => by rw [Term.val_var, hN σ h.1, Int.toNat_natCast]) (fun _ h => h) step
  refine (init.seq loop).mono (fun _ h => h) (fun _ h => h) ?_
  unfold fiberCost
  refine Nat.add_le_add_left ?_ _
  simp only [Term.toExpression_var, Expression.length]
  exact Nat.add_le_add (by decide) (Nat.mul_le_mul_left _ (by omega))

end B0180.Ram
