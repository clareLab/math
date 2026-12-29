module

public import B0180.Algorithm.LevelSetup

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

open Finset

variable {d Q base : ℕ} [NeZero d] {Λ : AddSubgroup (Fin d → ℤ)}

def tauLevelStep : Command :=
  .seq (.assign 180 (.var 181 + .var 181 * 2 * .var 180)) (.assign 181 (.var 181 * 2))

def tauLevel : Command :=
  .seq (.seq (.assign 180 1) (.assign 181 2)) (.loop 182 (.var 164) tauLevelStep)

def TauValue (F : State → Prop) (i : ℕ) (σ : State) : Prop :=
  F σ ∧ σ.arrays 1 180 = (tau i : ℤ) ∧ σ.arrays 1 181 = ((2 ^ (i + 1) : ℕ) : ℤ)

omit [NeZero d] in
theorem triple_tauLevelStep {F : State → Prop} (hF : ∀ k, 180 ≤ k → k ≤ 182 → VarStable F k)
    {D : ℕ} (hQ : 2 ^ ((D + 3) ^ 2) ≤ Q) {i : ℕ} (hi : i < D) :
    Triple Q base tauLevelStep (fun σ => TauValue F i σ ∧ σ.arrays 1 182 = i)
      (TauValue F (i + 1)) 150 := by
  rintro σ ⟨⟨hFσ, h30, h31⟩, -⟩
  have ht := tau_le_pow (i + 1)
  have htd : 2 ^ ((i + 1 + 2) ^ 2) ≤ 2 ^ ((D + 3) ^ 2) :=
    Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have hp2 : 2 ^ (i + 2) ≤ 2 ^ (i + 2) * tau i := Nat.le_mul_of_pos_right _ (one_le_tau i)
  have e2 : 2 ^ (i + 1) * 2 = 2 ^ (i + 2) := by ring
  have hexp : tau (i + 1) = 2 ^ (i + 1) + 2 ^ (i + 2) * tau i := rfl
  have hv : (Term.var 181 + Term.var 181 * 2 * Term.var 180).val Q base σ =
      (tau (i + 1) : ℤ) := by
    rw [Term.val_add_nat (Term.val_var_nat h31) (Term.val_mul_nat (Term.val_mul_nat
      (Term.val_var_nat h31) (Term.val_ofNat 2) (by omega)) (Term.val_var_nat h30)
      (by rw [e2]; omega)) (by rw [e2]; omega), e2, hexp]
  have hstate : tauLevelStep.exec Q base σ =
      (σ.write 1 180 (tau (i + 1) : ℤ)).write 1 181
        ((Term.var 181 * 2).val Q base (σ.write 1 180 (tau (i + 1) : ℤ))) := by
    rw [tauLevelStep, Command.exec_seq, Command.exec_assign, Command.exec_assign, hv]
  have h31' : (σ.write 1 180 (tau (i + 1) : ℤ)).arrays 1 181 = ((2 ^ (i + 1) : ℕ) : ℤ) :=
    (write_var_ne (show (181 : ℕ) ≠ 180 by decide) _).trans h31
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [hstate]
    exact hF 181 (by norm_num) (by norm_num) _ _ (hF 180 le_rfl (by norm_num) _ _ hFσ)
  · rw [hstate, write_var_ne (show (180 : ℕ) ≠ 181 by decide), write_var_self]
  · rw [hstate, write_var_self, Term.val_mul_nat (Term.val_var_nat h31') (Term.val_ofNat 2)
      (by omega), pow_succ 2 (i + 1)]
  · rw [tauLevelStep, Command.cost_seq]
    simp only [Command.cost, Term.toExpression_add, Term.toExpression_mul,
      Term.toExpression_var, Term.toExpression_ofNat, Expression.length, length_wrapExpression]
    omega

omit [NeZero d] in
theorem triple_tauLevel {F : State → Prop} (hF : ∀ k, 180 ≤ k → k ≤ 182 → VarStable F k)
    {D i : ℕ} (hQ : 2 ^ ((D + 3) ^ 2) ≤ Q) (hi : i ≤ D) (h164 : ∀ σ, F σ → σ.arrays 1 164 = i) :
    Triple Q base tauLevel F (fun σ => F σ ∧ σ.arrays 1 180 = (tau i : ℤ))
      (100 + D * 200) := by
  have h1a : Triple Q base (.assign 180 1) F
      (fun σ => F σ ∧ σ.arrays 1 180 = (tau 0 : ℤ)) 8 :=
    (Triple.assign fun σ h => ⟨hF 180 le_rfl (by norm_num) σ _ h, by
      rw [write_var_self]; simp [tau]⟩).mono (fun _ h => h) (fun _ h => h)
      (by simp [Expression.length])
  have h1b : Triple Q base (.assign 181 2) (fun σ => F σ ∧ σ.arrays 1 180 = (tau 0 : ℤ))
      (TauValue F 0) 8 :=
    (Triple.assign fun σ h => ⟨hF 181 (by norm_num) (by norm_num) σ _ h.1,
      (write_var_ne (show (180 : ℕ) ≠ 181 by decide) _).trans h.2, by
        rw [write_var_self]; simp⟩).mono (fun _ h => h) (fun _ h => h)
      (by simp [Expression.length])
  have h1 : Triple Q base (.seq (.assign 180 1) (.assign 181 2)) F (TauValue F 0) 20 :=
    (h1a.seq h1b).mono (fun _ h => h) (fun _ h => h) (by omega)
  have hstab : ∀ m < i, VarStable (TauValue F m) 182 := fun m _ σ v h =>
    ⟨hF 182 (by norm_num) le_rfl σ v h.1, (write_var_ne (by decide) _).trans h.2.1,
      (write_var_ne (by decide) _).trans h.2.2⟩
  have h2 := Triple.loop_var (Q := Q) (base := base) (k := 182) (e := .var 164) (N := i)
    (b := tauLevelStep) (T := 150) (P := TauValue F 0) (I := TauValue F)
    (fun σ h => by rw [Term.val_var, h164 σ h.1, Int.toNat_natCast]) (fun σ h => h) hstab
    fun m hm => triple_tauLevelStep hF hQ (by omega)
  refine (h1.seq h2).mono (fun _ h => h) (fun σ h => ⟨h.1, h.2.1⟩) ?_
  simp only [Term.toExpression_var, Expression.length]
  have := Nat.mul_le_mul_right 197 hi
  omega

theorem triple_cell {H : State → Prop} {idx e : Term} {i : ℕ} {v : ℤ}
    (hi : ∀ σ, H σ → idx.val Q base σ = i) (hiQ : i < Q) (he : ∀ σ, H σ → e.val Q base σ = v)
    (hH : ∀ σ x, H σ → H (σ.write 42 i x)) :
    Triple Q base (.put 40 idx e) H (fun σ => H σ ∧ σ.arrays 42 i = v)
      (idx.toExpression.length + e.toExpression.length + 14) :=
  Triple.put fun σ h => by
    rw [hi σ h, emod_nat hiQ, he σ h]
    exact ⟨hH σ _ h, by rw [State.write_arrays, ite_eq_left ⟨rfl, rfl⟩]⟩

def entryIndex (k : ℕ) : Term := 8 * .var 155 + .lit (k : ℤ)

theorem val_entryIndex {σ : State} {m k : ℕ} (h : σ.arrays 1 155 = m) (hQ : 8 * m + k ≤ Q) :
    (entryIndex k).val Q base σ = ((8 * m + k : ℕ) : ℤ) :=
  Term.val_add_nat (Term.val_mul_nat (Term.val_ofNat 8) (Term.val_var_nat h) (by omega))
    (Term.val_lit (k : ℤ)) hQ

def entryHead : Command :=
  .seq (.put 40 (entryIndex 0) (.var 152)) (.put 40 (entryIndex 1) (.var 153 - .var 152))

def entryTail : Command :=
  .seq (.put 40 (entryIndex 5) (.var 103)) (.put 40 (entryIndex 6) (.var 106))

def entryMiddle : Command :=
  .seq (.put 40 (entryIndex 2) (.var 72))
    (.seq (.put 40 (entryIndex 3) (.var 180 * .var 72)) (.put 40 (entryIndex 4) (.var 161)))

def tableEntry : Command := .seq entryHead (.seq entryMiddle entryTail)

def tableEntryZero : Command := .seq entryHead entryTail

def EntryFrame (H : State → Prop) (m lo hi : ℕ) : Prop :=
  ∀ σ k x, lo ≤ k → k < hi → H σ → H (σ.write 42 (8 * m + k) x)

theorem triple_entryHead {H : State → Prop} {m p0 p1 : ℕ} (hH : EntryFrame H m 0 2)
    (h155 : ∀ σ, H σ → σ.arrays 1 155 = m) (h152 : ∀ σ, H σ → σ.arrays 1 152 = p0)
    (h153 : ∀ σ, H σ → σ.arrays 1 153 = p1) (hp : p0 ≤ p1) (hQ : 8 * m + 8 + p1 ≤ Q) :
    Triple Q base entryHead H (fun σ => (H σ ∧ σ.arrays 42 (8 * m) = p0) ∧
      σ.arrays 42 (8 * m + 1) = ((p1 - p0 : ℕ) : ℤ)) 200 := by
  have c0 := triple_cell (Q := Q) (base := base) (H := H) (idx := entryIndex 0) (e := .var 152)
    (i := 8 * m + 0) (v := p0) (fun σ h => val_entryIndex (h155 σ h) (by omega)) (by omega)
    (fun σ h => Term.val_var_nat (h152 σ h)) (fun σ x h => hH σ 0 x le_rfl (by omega) h)
  have c1 := triple_cell (Q := Q) (base := base)
    (H := fun σ => H σ ∧ σ.arrays 42 (8 * m + 0) = p0) (idx := entryIndex 1)
    (e := .var 153 - .var 152) (i := 8 * m + 1) (v := ((p1 - p0 : ℕ) : ℤ))
    (fun σ h => val_entryIndex (h155 σ h.1) (by omega)) (by omega)
    (fun σ h => Term.val_sub_nat (Term.val_var_nat (h153 σ h.1)) (Term.val_var_nat (h152 σ h.1))
      hp (by omega))
    (fun σ x h => ⟨hH σ 1 x (by omega) (by omega) h.1, by
      rw [State.write_arrays, ite_eq_right (by omega)]; exact h.2⟩)
  exact (c0.seq c1).mono (fun _ h => h) (fun _ h => h)
    (by simp [entryIndex, Expression.length])

omit [NeZero d] in
theorem triple_entryTail {H : State → Prop} {m B : ℕ} (hH : EntryFrame H m 5 7)
    (h155 : ∀ σ, H σ → σ.arrays 1 155 = m) (ht : ∀ σ, H σ → TableLevel d B m σ)
    (hQ : 8 * m + 8 ≤ Q) :
    Triple Q base entryTail H (fun σ => (H σ ∧ σ.arrays 42 (8 * m + 5) = tableOffset d B m) ∧
      σ.arrays 42 (8 * m + 6) = reductionRadius d B m) 200 := by
  have c0 := triple_cell (Q := Q) (base := base) (H := H) (idx := entryIndex 5) (e := .var 103)
    (i := 8 * m + 5) (v := tableOffset d B m) (fun σ h => val_entryIndex (h155 σ h) (by omega))
    (by omega) (fun σ h => (ht σ h).1) (fun σ x h => hH σ 5 x le_rfl (by omega) h)
  have c1 := triple_cell (Q := Q) (base := base)
    (H := fun σ => H σ ∧ σ.arrays 42 (8 * m + 5) = tableOffset d B m) (idx := entryIndex 6)
    (e := .var 106) (i := 8 * m + 6) (v := reductionRadius d B m)
    (fun σ h => val_entryIndex (h155 σ h.1) (by omega)) (by omega) (fun σ h => (ht σ h.1).2)
    (fun σ x h => ⟨hH σ 6 x (by omega) (by omega) h.1, by
      rw [State.write_arrays, ite_eq_right (by omega)]; exact h.2⟩)
  exact (c0.seq c1).mono (fun _ h => h) (fun _ h => h)
    (by simp [entryIndex, Expression.length])

theorem triple_entryMiddle {H : State → Prop} {m : ℕ} (hH : EntryFrame H m 2 5)
    (h155 : ∀ σ, H σ → σ.arrays 1 155 = m) (hp : ∀ σ, H σ → LevelParams Λ m σ)
    (h180 : ∀ σ, H σ → σ.arrays 1 180 = (tau (m - 1) : ℤ)) (hQ : 8 * m + 8 ≤ Q)
    (hc : tau (m - 1) * cl Λ (m - 1) ≤ Q) :
    Triple Q base entryMiddle H (fun σ => ((H σ ∧ σ.arrays 42 (8 * m + 2) = cl Λ (m - 1)) ∧
      σ.arrays 42 (8 * m + 3) = ((tau (m - 1) * cl Λ (m - 1) : ℕ) : ℤ)) ∧
      σ.arrays 42 (8 * m + 4) = ((pv (cv Λ) (m - 1) : Fin d) : ℕ)) 300 := by
  have c0 := triple_cell (Q := Q) (base := base) (H := H) (idx := entryIndex 2) (e := .var 72)
    (i := 8 * m + 2) (v := cl Λ (m - 1)) (fun σ h => val_entryIndex (h155 σ h) (by omega))
    (by omega) (fun σ h => (hp σ h).2.1) (fun σ x h => hH σ 2 x le_rfl (by omega) h)
  let H1 := fun σ => H σ ∧ σ.arrays 42 (8 * m + 2) = cl Λ (m - 1)
  have c1 := triple_cell (Q := Q) (base := base) (H := H1) (idx := entryIndex 3)
    (e := .var 180 * .var 72) (i := 8 * m + 3) (v := ((tau (m - 1) * cl Λ (m - 1) : ℕ) : ℤ))
    (fun σ h => val_entryIndex (h155 σ h.1) (by omega)) (by omega)
    (fun σ h => Term.val_mul_nat (Term.val_var_nat (h180 σ h.1))
      (Term.val_var_nat (hp σ h.1).2.1) hc)
    (fun σ x h => ⟨hH σ 3 x (by omega) (by omega) h.1, by
      rw [State.write_arrays, ite_eq_right (by omega)]; exact h.2⟩)
  let H2 := fun σ => H1 σ ∧ σ.arrays 42 (8 * m + 3) = ((tau (m - 1) * cl Λ (m - 1) : ℕ) : ℤ)
  have c2 := triple_cell (Q := Q) (base := base) (H := H2) (idx := entryIndex 4)
    (e := .var 161) (i := 8 * m + 4) (v := ((pv (cv Λ) (m - 1) : Fin d) : ℕ))
    (fun σ h => val_entryIndex (h155 σ h.1.1) (by omega)) (by omega)
    (fun σ h => (hp σ h.1.1).2.2.2.2)
    (fun σ x h => ⟨⟨hH σ 4 x (by omega) (by omega) h.1.1, by
      rw [State.write_arrays, ite_eq_right (by omega)]; exact h.1.2⟩, by
      rw [State.write_arrays, ite_eq_right (by omega)]; exact h.2⟩)
  exact (c0.seq (c1.seq c2)).mono (fun _ h => h) (fun _ h => h)
    (by simp [entryIndex, Expression.length])

end B0180.Ram
