module

public import B0180.Algorithm.TableRows
public import B0180.Algorithm.Reduction

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

variable {d Q base R offset : ℕ} {F : State → Prop} {f : (Fin d → ℤ) → Fin d → ℤ}

def tableCommand (body : Command) :=
  Command.loop 108 (.var 111)
    (.seq (.seq (decodeCommand 19 (.var 110) (.var 108)) body) storeVector)

def tableCost (d R T : ℕ) := 50 + (2 * R + 1) ^ d * (T + 250 + d * 650)

theorem triple_table {body : Command} {T : ℕ} (hf : TableInput d Q base offset R F)
    (hb : TableBounds d R offset Q) (hv : body.writesVar 108 = false)
    (ha : body.writesArray 23 = false)
    (hbody : ∀ z, nrm z ≤ R → Triple Q base body (fun σ => F σ ∧ Slot d 19 z σ)
      (fun σ => F σ ∧ Slot d 22 (f z) σ) T) :
    Triple Q base (tableCommand body) F (fun σ => F σ ∧ VectorTable 23 offset R f σ)
      (tableCost d R T) := by
  let I := fun m σ => F σ ∧ TableRows offset R f m σ
  refine (Triple.loop (I := I) (N := (2 * R + 1) ^ d) (T := T + 200 + d * 650)
    (fun σ h => by rw [Term.val_var, hf.size σ h, Int.toNat_natCast])
    (fun σ h => ⟨h, fun j hj => absurd hj (Nat.not_lt_zero _)⟩) fun m hm => ?_).mono
    (fun _ h => h) (fun _ h => h) ?_
  · let G := fun σ => I m σ ∧ σ.arrays 1 108 = m
    have g70 : VarStable G 70 :=
      (hf.v70.and (varStable_tableRows _ _ _ _ _)).and (varStable_var (by decide) _)
    have g71 : VarStable G 71 :=
      (hf.v71.and (varStable_tableRows _ _ _ _ _)).and (varStable_var (by decide) _)
    have a19 : ArrayStable G 19 :=
      (hf.a19.and (arrayStable_tableRows (by decide) _ _ _ _)).and (arrayStable_var _ _ _)
    have dec := triple_decode (R := .var 110) (idx := .var 108) g70 g71 a19
      (fun σ h => hf.dim σ h.1.1) (fun σ h => Term.val_var_nat (hf.radius σ h.1.1))
      (fun _ h => Term.val_var_nat h.2) hb.radius hb.dim
    have run : Triple Q base body (fun σ => G σ ∧ Slot d 19 (boxVec R m) σ)
        (fun σ => G σ ∧ Slot d 22 (f (boxVec R m)) σ) T := by
      intro σ h
      obtain ⟨⟨hf', hr⟩, hc⟩ := hbody _ (mem_box.1 (boxVec_mem R m)) σ ⟨h.1.1.1, h.2⟩
      refine ⟨⟨⟨⟨hf', fun j hj t => ?_⟩, (Command.exec_var_eq body 108 hv σ).trans h.1.2⟩,
        hr⟩, hc⟩
      exact (congrFun (Command.exec_array_eq body 23 ha σ) _).trans (h.1.1.2 j hj t)
    refine ((dec.seq run).seq (triple_storeVector hf hb hm)).mono
      (fun σ h => ?_) (fun _ h => h) ?_
    · obtain ⟨τ, ⟨hτ, hr⟩, rfl⟩ := h
      exact ⟨⟨hf.v108 τ _ hτ, varStable_tableRows _ _ _ _ _ τ _ hr⟩, write_var_self _ _ _⟩
    · simp only [Term.toExpression_var, Expression.length]
      omega
  · simp only [tableCost, Term.toExpression_var, Expression.length]
    exact Nat.add_le_add (by decide) (Nat.mul_le_mul_left _ (by omega))

theorem triple_tableZero (hf : TableInput d Q base offset R F)
    (hb : TableBounds d R offset Q) (h22 : ArrayStable F 22) :
    Triple Q base (tableCommand (copyCommand 19 22)) F
      (fun σ => F σ ∧ VectorTable 23 offset R (fun z : Fin d → ℤ => z) σ)
      (tableCost d R (50 + d * 100)) := by
  refine triple_table hf hb (by decide) (by decide) fun z _ => ?_
  exact (triple_copy (w := z) (hf.v70.and (varStable_slot 19 z 70))
    (h22.and (arrayStable_slot (by decide) z)) (fun σ h => hf.dim σ h.1)
    (fun _ h => h.2) hb.dim).mono (fun _ h => h) (fun _ h => ⟨h.1.1, h.2⟩) le_rfl

variable [NeZero d] {Λ : AddSubgroup (Fin d → ℤ)} {i o : ℕ}

theorem triple_tableSucc (hf : TableInput d Q base offset R F)
    (hb : TableBounds d R offset Q) (hprev : ReductionBounds d R o Q)
    (hin : ∀ z, ReductionInput Λ i R o z Q base (fun σ => F σ ∧ Slot d 19 z σ))
    (h : IsSection Λ i) (ho : Out Λ (Wc Λ i)) (hc : cl Λ i ≤ R) :
    Triple Q base (tableCommand reductionCommand) F
      (fun σ => F σ ∧ VectorTable 23 offset R (redS Λ (i + 1)) σ)
      (tableCost d R (reductionCost d R)) := by
  refine triple_table hf hb (by decide) (by decide) fun z hz => ?_
  exact (triple_reduction (hin z) hprev h ho hc hz).mono (fun _ h => h)
    (fun _ h => ⟨h.1.1, h.2⟩) le_rfl

end B0180.Ram
