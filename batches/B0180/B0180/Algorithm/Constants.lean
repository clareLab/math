module

public import B0180.Algorithm.Reach
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

open B0041.Statements

def tauStep : Command :=
  .seq (.assign 30 (.var 31 + .var 31 * 2 * .var 30)) (.assign 31 (.var 31 * 2))

def tauCommand : Command := .seq (.assign 30 1) (.seq (.assign 31 2) (.loop 32 inputDim tauStep))

def boundCommand : Command :=
  .seq (.assign 33 (.var 12 * (1 + .var 30)))
    (.seq (.assign 34 (inputDim * .var 33))
      (.seq (.assign 35 (6 * .var 33 + 6 * .var 34 + 4 * inputDim))
        (.assign 36 (4 * inputDim * (2 * inputDim + 1) * .var 35 + 10 * .var 34))))

def constantsCommand : Command := .seq tauCommand boundCommand

theorem tau_le_pow (i : ℕ) : tau i ≤ 2 ^ ((i + 2) ^ 2) := by
  induction i with
  | zero => simp [tau]
  | succ i ih =>
    have h1 : 1 ≤ tau i := one_le_tau i
    have hA : 2 ^ (i + 1) ≤ 2 ^ (i + 1) * tau i := Nat.le_mul_of_pos_right _ h1
    have hC : 2 ^ (i + 3) * tau i =
        2 ^ (i + 1) * tau i + 2 ^ (i + 1) * tau i + 2 ^ (i + 2) * tau i := by ring
    have step : 2 ^ (i + 1) + 2 ^ (i + 2) * tau i ≤ 2 ^ (i + 3) * tau i := by
      rw [hC]
      omega
    have hD : 2 ^ (i + 3) * 2 ^ ((i + 2) ^ 2) ≤ 2 ^ ((i + 1 + 2) ^ 2) := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    calc tau (i + 1) = 2 ^ (i + 1) + 2 ^ (i + 2) * tau i := rfl
      _ ≤ 2 ^ (i + 3) * tau i := step
      _ ≤ 2 ^ (i + 3) * 2 ^ ((i + 2) ^ 2) := Nat.mul_le_mul_left _ ih
      _ ≤ 2 ^ ((i + 1 + 2) ^ 2) := hD

variable {d n Q base : ℕ} {s : Fin d → Equiv.Perm (Fin n)}

def TauState (F : State → Prop) (i : ℕ) (σ : State) : Prop :=
  F σ ∧ σ.arrays 1 30 = (tau i : ℤ) ∧ σ.arrays 1 31 = ((2 ^ (i + 1) : ℕ) : ℤ)

theorem triple_tauStep {F : State → Prop}
    (hF : ∀ σ k v, 30 ≤ k → k ≤ 32 → F σ → F (σ.write 1 k v)) (hQ : 2 ^ ((d + 3) ^ 2) ≤ Q)
    {i : ℕ} (hi : i < d) :
    Triple Q base tauStep (fun σ => ∃ τ, TauState F i τ ∧ σ = τ.write 1 32 i)
      (TauState F (i + 1)) 150 := by
  intro σ ⟨τ, ⟨hFτ, h30, h31⟩, hσ⟩
  subst hσ
  have h30' := (write_var_ne (show (30 : ℕ) ≠ 32 by decide) (i : ℤ)).trans h30
  have h31' := (write_var_ne (show (31 : ℕ) ≠ 32 by decide) (i : ℤ)).trans h31
  have ht := tau_le_pow (i + 1)
  have htd : 2 ^ ((i + 1 + 2) ^ 2) ≤ 2 ^ ((d + 3) ^ 2) :=
    Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have hp2 : 2 ^ (i + 2) ≤ 2 ^ (i + 2) * tau i := Nat.le_mul_of_pos_right _ (one_le_tau i)
  have e2 : 2 ^ (i + 1) * 2 = 2 ^ (i + 2) := by ring
  have hexp : tau (i + 1) = 2 ^ (i + 1) + 2 ^ (i + 2) * tau i := rfl
  have hv : (Term.var 31 + Term.var 31 * 2 * Term.var 30).val Q base (τ.write 1 32 i) =
      (tau (i + 1) : ℤ) := by
    rw [Term.val_add_nat (Term.val_var_nat h31') (Term.val_mul_nat (Term.val_mul_nat
      (Term.val_var_nat h31') (Term.val_ofNat 2) (by omega)) (Term.val_var_nat h30')
      (by rw [e2]; omega)) (by rw [e2]; omega), e2, hexp]
  have hstate : tauStep.exec Q base (τ.write 1 32 i) =
      ((τ.write 1 32 i).write 1 30 (tau (i + 1) : ℤ)).write 1 31
        ((Term.var 31 * 2).val Q base ((τ.write 1 32 i).write 1 30 (tau (i + 1) : ℤ))) := by
    rw [tauStep, Command.exec_seq, Command.exec_assign, Command.exec_assign, hv]
  have h31'' : ((τ.write 1 32 i).write 1 30 (tau (i + 1) : ℤ)).arrays 1 31 =
      ((2 ^ (i + 1) : ℕ) : ℤ) := (write_var_ne (show (31 : ℕ) ≠ 30 by decide) _).trans h31'
  refine ⟨⟨hF _ 31 _ (by norm_num) (by norm_num) (hF _ 30 _ le_rfl (by norm_num)
    (hF _ 32 _ (by norm_num) le_rfl hFτ)), ?_, ?_⟩, ?_⟩
  · rw [hstate, write_var_ne (show (30 : ℕ) ≠ 31 by decide), write_var_self]
  · rw [hstate, write_var_self, Term.val_mul_nat (Term.val_var_nat h31'') (Term.val_ofNat 2)
      (by omega), pow_succ 2 (i + 1)]
  · rw [tauStep, Command.cost_seq]
    simp only [Command.cost, Term.toExpression_add, Term.toExpression_mul,
      Term.toExpression_var, Term.toExpression_ofNat, Expression.length, length_wrapExpression]
    omega

theorem triple_tauCommand (hb : Sizes d n Q base) {F : State → Prop}
    (hF : ∀ σ k v, 30 ≤ k → k ≤ 32 → F σ → F (σ.write 1 k v)) (hin : ∀ σ, F σ → Input s σ)
    (hQ : 2 ^ ((d + 3) ^ 2) ≤ Q) :
    Triple Q base tauCommand F (fun σ => F σ ∧ σ.arrays 1 30 = (tau d : ℤ)) (100 + d * 200) := by
  have h1a : Triple Q base (.assign 30 1) F
      (fun σ => F σ ∧ σ.arrays 1 30 = (tau 0 : ℤ)) 8 :=
    (Triple.assign fun σ h => ⟨hF σ 30 _ le_rfl (by norm_num) h, by
      rw [write_var_self]; simp [tau]⟩).mono (fun _ h => h) (fun _ h => h)
      (by simp [Expression.length])
  have h1b : Triple Q base (.assign 31 2) (fun σ => F σ ∧ σ.arrays 1 30 = (tau 0 : ℤ))
      (TauState F 0) 8 :=
    (Triple.assign fun σ h => ⟨hF σ 31 _ (by norm_num) (by norm_num) h.1,
      (write_var_ne (show (30 : ℕ) ≠ 31 by decide) _).trans h.2, by
        rw [write_var_self]; simp⟩).mono (fun _ h => h) (fun _ h => h)
      (by simp [Expression.length])
  have h2 := Triple.loop (Q := Q) (base := base) (k := 32) (e := inputDim) (N := d)
    (b := tauStep) (T := 150) (P := TauState F 0) (I := TauState F)
    (fun σ h => by rw [val_inputDim (hin σ h.1) hb, Int.toNat_natCast]) (fun σ h => h)
    fun i hi => triple_tauStep hF hQ hi
  refine (h1a.seq (h1b.seq h2)).mono (fun _ h => h) (fun σ h => ⟨h.1, h.2.1⟩) ?_
  simp only [inputDim, Term.toExpression_input, Term.toExpression_ofNat, Expression.length,
    length_systemCell]
  omega

def BoundState (F : State → Prop) (σ : State) : Prop :=
  F σ ∧ σ.arrays 1 33 = (c0B d : ℤ) ∧ σ.arrays 1 34 = (c1B d : ℤ) ∧
    σ.arrays 1 35 = (kRho d : ℤ) ∧ σ.arrays 1 36 = (aB d : ℤ)

theorem triple_boundCommand (hb : Sizes d n Q base) {F : State → Prop}
    (hF : ∀ σ k v, 33 ≤ k → k ≤ 36 → F σ → F (σ.write 1 k v)) (hin : ∀ σ, F σ → Input s σ)
    (hd : 1 ≤ d) (hQ : aB d ≤ Q) :
    Triple Q base boundCommand
      (fun σ => F σ ∧ σ.arrays 1 30 = (tau d : ℤ) ∧ σ.arrays 1 12 = ((2 ^ d : ℕ) : ℤ))
      (BoundState (d := d) F) 2000 := by
  have hc1 : c1B d = d * c0B d := rfl
  have hk : kRho d = 6 * c0B d + 6 * c1B d + 4 * d := rfl
  have ha : aB d = 4 * d * (2 * d + 1) * kRho d + 10 * c1B d := rfl
  have hc0 : c0B d = 2 ^ d * (1 + tau d) := rfl
  have hc0pos := one_le_c0B d
  have htc : 1 + tau d ≤ c0B d := by
    rw [hc0]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have hkpos : 1 ≤ kRho d := by omega
  have hdd : 2 * d + 1 ≤ 4 * d * (2 * d + 1) := by nlinarith
  have hmul : 4 * d * (2 * d + 1) ≤ 4 * d * (2 * d + 1) * kRho d :=
    Nat.le_mul_of_pos_right _ hkpos
  have hkle : kRho d ≤ 4 * d * (2 * d + 1) * kRho d := Nat.le_mul_of_pos_left _ (by nlinarith)
  have hs1 : Triple Q base (.assign 33 (.var 12 * (1 + .var 30)))
      (fun σ => F σ ∧ σ.arrays 1 30 = (tau d : ℤ) ∧ σ.arrays 1 12 = ((2 ^ d : ℕ) : ℤ))
      (fun σ => F σ ∧ σ.arrays 1 33 = (c0B d : ℤ)) 100 :=
    (Triple.assign fun σ ⟨hFσ, h30, h12⟩ => ⟨hF σ 33 _ le_rfl (by norm_num) hFσ, by
      rw [write_var_self, Term.val_mul_nat (Term.val_var_nat h12) (Term.val_add_nat
        (Term.val_ofNat 1) (Term.val_var_nat h30) (by omega)) (by rw [← hc0]; omega), hc0]⟩).mono
      (fun _ h => h) (fun _ h => h) (by
        simp only [Term.toExpression_add, Term.toExpression_mul, Term.toExpression_var,
          Term.toExpression_ofNat, Expression.length, length_wrapExpression]
        omega)
  have hs2 : Triple Q base (.assign 34 (inputDim * .var 33))
      (fun σ => F σ ∧ σ.arrays 1 33 = (c0B d : ℤ))
      (fun σ => F σ ∧ σ.arrays 1 33 = (c0B d : ℤ) ∧ σ.arrays 1 34 = (c1B d : ℤ)) 100 :=
    (Triple.assign fun σ ⟨hFσ, h33⟩ => ⟨hF σ 34 _ (by norm_num) (by norm_num) hFσ,
      (write_var_ne (show (33 : ℕ) ≠ 34 by decide) _).trans h33, by
      rw [write_var_self, Term.val_mul_nat (val_inputDim (hin σ hFσ) hb) (Term.val_var_nat h33)
        (by rw [← hc1]; omega), hc1]⟩).mono (fun _ h => h) (fun _ h => h) (by
        simp only [inputDim, Term.toExpression_input, Term.toExpression_mul,
          Term.toExpression_var, Term.toExpression_ofNat, Expression.length,
          length_wrapExpression, length_systemCell]
        omega)
  have hs3 : Triple Q base (.assign 35 (6 * .var 33 + 6 * .var 34 + 4 * inputDim))
      (fun σ => F σ ∧ σ.arrays 1 33 = (c0B d : ℤ) ∧ σ.arrays 1 34 = (c1B d : ℤ))
      (fun σ => F σ ∧ σ.arrays 1 33 = (c0B d : ℤ) ∧ σ.arrays 1 34 = (c1B d : ℤ) ∧
        σ.arrays 1 35 = (kRho d : ℤ)) 200 :=
    (Triple.assign fun σ ⟨hFσ, h33, h34⟩ => ⟨hF σ 35 _ (by norm_num) (by norm_num) hFσ,
      (write_var_ne (show (33 : ℕ) ≠ 35 by decide) _).trans h33,
      (write_var_ne (show (34 : ℕ) ≠ 35 by decide) _).trans h34, by
      rw [write_var_self, Term.val_add_nat (Term.val_add_nat (Term.val_mul_nat (Term.val_ofNat 6)
        (Term.val_var_nat h33) (by omega)) (Term.val_mul_nat (Term.val_ofNat 6)
        (Term.val_var_nat h34) (by omega)) (by omega)) (Term.val_mul_nat (Term.val_ofNat 4)
        (val_inputDim (hin σ hFσ) hb) (by omega)) (by rw [← hk]; omega), hk]⟩).mono
      (fun _ h => h) (fun _ h => h) (by
        simp only [inputDim, Term.toExpression_input, Term.toExpression_add,
          Term.toExpression_mul, Term.toExpression_var, Term.toExpression_ofNat,
          Expression.length, length_wrapExpression, length_systemCell]
        omega)
  have hs4 : Triple Q base
      (.assign 36 (4 * inputDim * (2 * inputDim + 1) * .var 35 + 10 * .var 34))
      (fun σ => F σ ∧ σ.arrays 1 33 = (c0B d : ℤ) ∧ σ.arrays 1 34 = (c1B d : ℤ) ∧
        σ.arrays 1 35 = (kRho d : ℤ))
      (BoundState (d := d) F) 300 :=
    (Triple.assign fun σ ⟨hFσ, h33, h34, h35⟩ => by
      have hd' := val_inputDim (hin σ hFσ) hb
      refine ⟨hF σ 36 _ (by norm_num) le_rfl hFσ,
        (write_var_ne (show (33 : ℕ) ≠ 36 by decide) _).trans h33,
        (write_var_ne (show (34 : ℕ) ≠ 36 by decide) _).trans h34,
        (write_var_ne (show (35 : ℕ) ≠ 36 by decide) _).trans h35, ?_⟩
      rw [write_var_self, Term.val_add_nat (Term.val_mul_nat (Term.val_mul_nat
        (Term.val_mul_nat (Term.val_ofNat 4) hd' (by omega)) (Term.val_add_nat
        (Term.val_mul_nat (Term.val_ofNat 2) hd' (by omega)) (Term.val_ofNat 1) (by omega))
        (by omega)) (Term.val_var_nat h35) (by omega)) (Term.val_mul_nat (Term.val_ofNat 10)
        (Term.val_var_nat h34) (by omega)) (by rw [← ha]; omega), ha]).mono
      (fun _ h => h) (fun _ h => h) (by
        simp only [inputDim, Term.toExpression_input, Term.toExpression_add,
          Term.toExpression_mul, Term.toExpression_var, Term.toExpression_ofNat,
          Expression.length, length_wrapExpression, length_systemCell]
        omega)
  exact (hs1.seq (hs2.seq (hs3.seq hs4))).mono (fun _ h => h) (fun _ h => h) (by omega)

end B0180.Ram
