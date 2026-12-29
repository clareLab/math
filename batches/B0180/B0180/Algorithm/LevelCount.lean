module

public import B0180.Algorithm.UpperPass

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

variable {d Q base : ℕ} [NeZero d] {Λ : AddSubgroup (Fin d → ℤ)} {G : State → Prop}

def levelCount : Command :=
  .seq (.assign 191 0) (.loop 198 (.var 100) (.seq (loadRow 12 52 198)
    (.seq (normCommand 52) (.cond (Term.lt (.var 124) (.var 72)) .skip
      (.assign 191 (.var 191 + 1))))))

structure CountInput (Λ : AddSubgroup (Fin d → ℤ)) (R L ρ : ℕ) (Q base : ℕ)
    (G : State → Prop) : Prop where
  dim : ∀ σ, G σ → inputDim.val Q base σ = d
  chain : ∀ σ, G σ → RowsTable d 12 (cv Λ) (lev Λ R) σ
  top : ∀ σ, G σ → σ.arrays 1 100 = L
  radius : ∀ σ, G σ → σ.arrays 1 124 = ρ
  vars : ∀ k, k = 70 ∨ k = 72 ∨ k = 73 ∨ k = 191 ∨ k = 198 → VarStable G k
  slot : ArrayStable G 52

def countCost (d : ℕ) := 100 + d * (600 + d * 450)

omit [NeZero d] in
theorem triple_levelCount {R L ρ : ℕ} (hf : CountInput Λ R L ρ Q base G)
    (hL : L ≤ lev Λ R) (hρ : lev Λ ρ ≤ L) (hdQ : d * d + d < Q)
    (hc : ∀ i < lev Λ R, ∀ t : Fin d, |cv Λ i t| ≤ Q) :
    Triple Q base levelCount G (fun σ => G σ ∧ σ.arrays 1 191 = lev Λ ρ) (countCost d) := by
  have hLd : L ≤ d := hL.trans (lev_le_d Λ R)
  let I := fun m σ => G σ ∧ σ.arrays 1 191 = (min m (lev Λ ρ) : ℕ)
  have step : ∀ m < L, Triple Q base (.seq (loadRow 12 52 198)
      (.seq (normCommand 52) (.cond (Term.lt (.var 124) (.var 72)) .skip
        (.assign 191 (.var 191 + 1))))) (fun σ => I m σ ∧ σ.arrays 1 198 = m) (I (m + 1))
      (300 + d * 450) := by
    intro m hm
    have hmR : m < lev Λ R := by omega
    have ho := (out_of_lt_lev Λ hmR).1
    let F := fun σ => I m σ ∧ σ.arrays 1 198 = m
    have lr := triple_loadRow (Q := Q) (base := base) (F := F) (j := 12) (a := 52) (k := 198)
      (i := m) (w := cv Λ m) ((hf.vars 70 (by omega)).and (varStable_var (by decide) _) |>.and
        (varStable_var (by decide) _))
      ((hf.slot.and (arrayStable_var _ _ _)).and (arrayStable_var _ _ _))
      (fun σ h => hf.dim σ h.1.1) (fun σ h => h.2)
      (fun σ h t => hf.chain σ h.1.1 m hmR t) (by omega) hdQ
    let F2 := fun σ => F σ ∧ Slot d 52 (cv Λ m) σ
    have nm := triple_norm (Q := Q) (base := base) (F := F2) (a := 52) (w := cv Λ m)
      (((hf.vars 70 (by omega)).and (varStable_var (by decide) _) |>.and
        (varStable_var (by decide) _)).and (varStable_slot _ _ _))
      (((hf.vars 72 (by omega)).and (varStable_var (by decide) _) |>.and
        (varStable_var (by decide) _)).and (varStable_slot _ _ _))
      (((hf.vars 73 (by omega)).and (varStable_var (by decide) _) |>.and
        (varStable_var (by decide) _)).and (varStable_slot _ _ _))
      (fun σ h => hf.dim σ h.1.1.1) (fun σ h => h.2) (hc m hmR) (by omega)
    let F3 := fun σ => F2 σ ∧ σ.arrays 1 72 = (nrm (cv Λ m) : ℤ)
    have no : (ρ : ℤ) < (cl Λ m : ℤ) → Triple Q base .skip F3 (I (m + 1)) 100 := by
      intro hlt
      refine Triple.skip_of fun σ h => ⟨h.1.1.1.1, ?_⟩
      rw [h.1.1.1.2]
      have h1 : ¬ m < lev Λ ρ := by
        rw [lt_lev_iff ho]
        exact_mod_cast not_le.2 hlt
      congr 1
      omega
    have yes : ¬ (ρ : ℤ) < (cl Λ m : ℤ) →
        Triple Q base (.assign 191 (.var 191 + 1)) F3 (I (m + 1)) 100 := by
      intro hlt
      refine (Triple.assign fun σ h => ⟨hf.vars 191 (by omega) σ _ h.1.1.1.1, ?_⟩).mono
        (fun _ h => h) (fun _ h => h) (by simp [Expression.length])
      have hmin := min_le_right m (lev Λ ρ)
      have hρd := hρ.trans hLd
      rw [write_var_self, Term.val_add_nat (Term.val_var_nat h.1.1.1.2) (Term.val_ofNat 1)
        (by omega)]
      have h1 : m < lev Λ ρ := by
        rw [lt_lev_iff ho]
        exact_mod_cast not_lt.1 hlt
      congr 1
      omega
    have ce := Triple.cond_lt (Q := Q) (base := base) (P := F3) (R := I (m + 1))
      (X := .var 124) (Y := .var 72) (a := .skip) (b := .assign 191 (.var 191 + 1))
      (x := (ρ : ℤ)) (y := (cl Λ m : ℤ)) (T := 100) (fun σ h => hf.radius σ h.1.1.1.1)
      (fun σ h => h.2) no yes
    refine (lr.seq (nm.seq ce)).mono (fun _ h => h) (fun _ h => h) ?_
    simp only [Term.toExpression_lt, Term.toExpression_var, Expression.length]
    omega
  have lp := Triple.loop_var (Q := Q) (base := base) (k := 198) (e := .var 100) (N := L)
    (T := 300 + d * 450) (P := fun σ => G σ ∧ σ.arrays 1 191 = (0 : ℕ)) (I := I)
    (fun σ h => by rw [Term.val_var, hf.top σ h.1, Int.toNat_natCast])
    (fun σ h => ⟨h.1, by rw [h.2, Nat.zero_min]⟩)
    (fun m _ => (hf.vars 198 (by omega)).and (varStable_var (by decide) _)) step
  have a0 : Triple Q base (.assign 191 0) G (fun σ => G σ ∧ σ.arrays 1 191 = (0 : ℕ)) 8 :=
    Triple.assign fun σ h => ⟨hf.vars 191 (by omega) σ _ h, by rw [write_var_self]; rfl⟩
  refine (a0.seq lp).mono (fun _ h => h) (fun σ h => ⟨h.1, by
    rw [h.2, min_eq_right hρ]⟩) ?_
  simp only [countCost, Term.toExpression_var, Expression.length]
  have := Nat.mul_le_mul_right (347 + d * 450) hLd
  nlinarith

end B0180.Ram
