module

public import B0180.Algorithm.ReductionSize

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

variable {d B Q base i : ℕ} [NeZero d] {Λ : AddSubgroup (Fin d → ℤ)} {F : State → Prop}

structure GeneratorInput (Λ : AddSubgroup (Fin d → ℤ)) (i B Q base : ℕ)
    (F : State → Prop) : Prop where
  dim : ∀ σ, F σ → inputDim.val Q base σ = d
  index : ∀ σ, F σ → σ.arrays 1 80 = i
  chain : ∀ σ, F σ → RowsTable d 12 (cv Λ) (i + 1) σ
  gen : ∀ σ, F σ → RowsTable d 15 (hv Λ) (i + 1) σ
  pivot : ∀ σ, F σ → PivotTable (cv Λ) (i + 1) σ
  radius : ∀ σ, F σ → σ.arrays 1 110 = B
  constant : ∀ σ, F σ → σ.arrays 1 112 = kX d 1
  factor : ∀ σ, F σ → σ.arrays 1 113 = reductionFactor d
  vars : ∀ k, k = 70 ∨ k = 72 ∨ k = 73 ∨ k = 103 ∨ k = 104 ∨ k = 106 ∨ k = 107 →
    VarStable F k
  slot : ArrayStable F 18

def generatorParameters : Command :=
  .seq (.seq (.assign 103 (.var 109 - .var 115)) (.assign 104 (.var 112 * .var 110 / .var 72)))
    (.seq (.assign 106 (.var 113 * .var 110)) (.assign 107 (.get 14 (.var 80))))

def generatorCommand : Command :=
  .seq (.seq (.seq (loadRow 12 18 80) (normCommand 18)) (loadRow 15 18 80)) generatorParameters

def GeneratorData (Λ : AddSubgroup (Fin d → ℤ)) (i B o : ℕ) (σ : State) : Prop :=
  Slot d 18 (hv Λ i) σ ∧ σ.arrays 1 103 = o ∧ σ.arrays 1 104 = reductionLimit Λ i B ∧
    σ.arrays 1 106 = ((reductionFactor d * B : ℕ) : ℤ) ∧ σ.arrays 1 107 = (pv (cv Λ) i).1

theorem triple_generatorParameters {o stride : ℕ}
    (hf : GeneratorInput Λ i B Q base F)
    (h109 : ∀ σ, F σ → σ.arrays 1 109 = ((o + stride : ℕ) : ℤ))
    (h115 : ∀ σ, F σ → σ.arrays 1 115 = stride)
    (ho : Out Λ (Wc Λ i)) (hd : d < Q) (hoff : o + stride ≤ Q)
    (hQ : reductionFactor d * B ≤ Q) :
    Triple Q base generatorParameters
      (fun σ => (F σ ∧ σ.arrays 1 72 = cl Λ i) ∧ Slot d 18 (hv Λ i) σ)
      (fun σ => F σ ∧ GeneratorData Λ i B o σ) 300 := by
  intro σ h
  obtain ⟨⟨h0, hn⟩, hs⟩ := h
  have hi := lt_d_of_out Λ ho
  have hK : kX d 1 * B ≤ Q := by
    refine le_trans (Nat.mul_le_mul_right _ ?_) hQ
    have := Nat.le_mul_of_pos_left (kX d 1) (show 0 < 2 ^ d by positivity)
    unfold reductionFactor
    omega
  have e1 : (Term.var 109 - .var 115).val Q base σ = o := by
    rw [Term.val_sub_nat (Term.val_var_nat (h109 σ h0)) (Term.val_var_nat (h115 σ h0))
      (by omega) hoff, Nat.add_sub_cancel]
  let τ := σ.write 1 103 (o : ℤ)
  have f1 : F τ := hf.vars 103 (by decide) σ _ h0
  have hn' : τ.arrays 1 72 = cl Λ i := (write_var_ne (by decide) _).trans hn
  have e2 : (Term.var 112 * .var 110 / .var 72).val Q base τ = reductionLimit Λ i B :=
    val_ediv_nat (Term.val_mul_nat (Term.val_var_nat (hf.constant τ f1))
      (Term.val_var_nat (hf.radius τ f1)) hK) (Term.val_var_nat hn') (one_le_cl Λ ho)
  let υ := τ.write 1 104 (reductionLimit Λ i B)
  have f2 : F υ := hf.vars 104 (by decide) τ _ f1
  have e3 : (Term.var 113 * .var 110).val Q base υ = ((reductionFactor d * B : ℕ) : ℤ) :=
    Term.val_mul_nat (Term.val_var_nat (hf.factor υ f2)) (Term.val_var_nat (hf.radius υ f2)) hQ
  let ρ := υ.write 1 106 ((reductionFactor d * B : ℕ) : ℤ)
  have f3 : F ρ := hf.vars 106 (by decide) υ _ f2
  have e4 : (Term.get 14 (.var 80)).val Q base ρ = (pv (cv Λ) i).1 := by
    rw [Term.val_get_nat 14 (Term.val_var_nat (hf.index ρ f3)) (hi.trans hd),
      pv_eq_maxIndex (cv Λ) (hasPivots_succ ho) (Nat.lt_succ_self _)]
    exact hf.pivot ρ f3 i (Nat.lt_succ_self _)
  constructor
  · simp only [generatorParameters, Command.exec_seq, Command.exec_assign]
    rw [e1, e2, e3, e4]
    refine ⟨hf.vars 107 (by decide) ρ _ f3, ?_, ?_, ?_, ?_, write_var_self _ _ _⟩
    · exact varStable_slot 18 _ 107 ρ _ (varStable_slot 18 _ 106 υ _
        (varStable_slot 18 _ 104 τ _ (varStable_slot 18 _ 103 σ _ hs)))
    · rw [write_var_ne (by decide), write_var_ne (by decide), write_var_ne (by decide),
        write_var_self]
    · rw [write_var_ne (by decide), write_var_ne (by decide), write_var_self]
    · rw [write_var_ne (by decide), write_var_self]
  · simp [generatorParameters, Command.cost, Expression.length]

theorem triple_generator {o stride : ℕ} (hf : GeneratorInput Λ i B Q base F)
    (h109 : ∀ σ, F σ → σ.arrays 1 109 = ((o + stride : ℕ) : ℤ))
    (h115 : ∀ σ, F σ → σ.arrays 1 115 = stride)
    (ho : Out Λ (Wc Λ i)) (hc : cl Λ i ≤ B) (hd : d * d + d < Q)
    (hoff : o + stride ≤ Q) (hQ : reductionFactor d * B ≤ Q) :
    Triple Q base generatorCommand F (fun σ => F σ ∧ GeneratorData Λ i B o σ)
      (600 + d * 650) := by
  have hid := lt_d_of_out Λ ho
  have hB := (Nat.le_mul_of_pos_left B (reductionFactor_pos d)).trans hQ
  have load := triple_loadRow (j := 12) (w := cv Λ i)
    (hf.vars 70 (by decide)) hf.slot hf.dim hf.index
    (fun σ h => hf.chain σ h i (Nat.lt_succ_self _)) hid hd
  have norm := triple_norm (w := cv Λ i) (a := 18)
    ((hf.vars 70 (by decide)).and (varStable_slot 18 _ 70))
    ((hf.vars 72 (by decide)).and (varStable_slot 18 _ 72))
    ((hf.vars 73 (by decide)).and (varStable_slot 18 _ 73))
    (fun σ h => hf.dim σ h.1) (fun _ h => h.2) (fun t => by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast (natAbs_le_nrm (cv Λ i) t).trans (hc.trans hB)) (by omega)
  let G := fun σ => F σ ∧ σ.arrays 1 72 = cl Λ i
  have gen := triple_loadRow (F := G) (j := 15) (a := 18) (w := hv Λ i)
    ((hf.vars 70 (by decide)).and (varStable_var (by decide) _))
    (hf.slot.and (arrayStable_var _ _ _)) (fun σ h => hf.dim σ h.1)
    (fun σ h => hf.index σ h.1) (fun σ h => hf.gen σ h.1 i (Nat.lt_succ_self _)) hid hd
  have params := triple_generatorParameters hf h109 h115 ho (by omega) hoff hQ
  have nrmStep := (load.seq norm).mono (R' := G) (fun _ h => h)
    (fun _ h => ⟨h.1.1, h.2⟩) le_rfl
  exact ((nrmStep.seq gen).seq params).mono (fun _ h => h) (fun _ h => h) (by omega)

end B0180.Ram
