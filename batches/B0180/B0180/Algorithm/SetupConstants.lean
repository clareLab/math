module

public import B0180.Algorithm.Descent
public import B0180.Algorithm.CutBound
import Mathlib.Tactic.Linarith

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

variable {d Q base : ℕ} {F : State → Prop}

def setupConstants : Command :=
  .seq (mulPower 169 171 1 2 (inputDim * inputDim + 1))
    (.seq (.assign 167 (.var 169 * .var 30 * (1 + 2 * .var 12)))
      (.seq (.assign 163 (.var 169 * .var 30 * (1 + 3 * .var 12)))
        (.seq (.assign 166 (.var 169 *
            (.var 30 + .var 12 * (3 * .var 33 + 6 * .var 34 + .var 30) + .var 12 * .var 30)))
          (.seq (.assign 168 (3 * .var 12 * .var 30)) (.assign 140 (.var 80))))))

structure ConstantInput (d l : ℕ) (Q base : ℕ) (F : State → Prop) : Prop where
  dim : ∀ σ, F σ → inputDim.val Q base σ = d
  pow : ∀ σ, F σ → σ.arrays 1 12 = ((2 ^ d : ℕ) : ℤ)
  tau : ∀ σ, F σ → σ.arrays 1 30 = B0180.tau d
  c0 : ∀ σ, F σ → σ.arrays 1 33 = c0B d
  c1 : ∀ σ, F σ → σ.arrays 1 34 = c1B d
  level : ∀ σ, F σ → σ.arrays 1 80 = l
  vars : ∀ k, k = 140 ∨ k = 163 ∨ (166 ≤ k ∧ k ≤ 169) ∨ k = 171 → VarStable F k

def ConstantValues (d l : ℕ) (σ : State) : Prop :=
  σ.arrays 1 167 = qB d ∧ σ.arrays 1 163 = kD d ∧ σ.arrays 1 166 = kNorm d ∧
    σ.arrays 1 168 = sgB d ∧ σ.arrays 1 140 = l

theorem constantValues_var {l k : ℕ} (h : k ≠ 140 ∧ k ≠ 163 ∧ k ≠ 166 ∧ k ≠ 167 ∧ k ≠ 168) :
    VarStable (ConstantValues d l) k := fun _ v hc =>
  ⟨(write_var_ne (Ne.symm h.2.2.2.1) v).trans hc.1,
    (write_var_ne (Ne.symm h.2.1) v).trans hc.2.1,
    (write_var_ne (Ne.symm h.2.2.1) v).trans hc.2.2.1,
    (write_var_ne (Ne.symm h.2.2.2.2) v).trans hc.2.2.2.1,
    (write_var_ne (Ne.symm h.1) v).trans hc.2.2.2.2⟩

theorem constantValues_array {l b : ℕ} : ArrayStable (ConstantValues d l) b :=
  fun σ i v h => ⟨arrayStable_var _ _ _ σ i v h.1, arrayStable_var _ _ _ σ i v h.2.1,
    arrayStable_var _ _ _ σ i v h.2.2.1, arrayStable_var _ _ _ σ i v h.2.2.2.1,
    arrayStable_var _ _ _ σ i v h.2.2.2.2⟩

theorem constant_le (d : ℕ) :
    qB d ≤ 2 ^ (4 * (d + 4) ^ 2) ∧ kD d ≤ 2 ^ (4 * (d + 4) ^ 2) ∧
      kNorm d ≤ 2 ^ (4 * (d + 4) ^ 2) ∧ sgB d ≤ 2 ^ (4 * (d + 4) ^ 2) := by
  have h1 : 2 * d ^ 2 + 5 * d + 9 ≤ 4 * (d + 4) ^ 2 := by nlinarith
  have hs : sgB d ≤ 2 ^ (d ^ 2 + 3 * d + 4) := by
    unfold sgB
    have h3 : (3 : ℕ) ≤ 2 ^ 2 := by norm_num
    exact le_two_pow_of_le (le_two_pow_mul (le_two_pow_mul h3 le_rfl) (tau_le_two_pow d))
      (by ring_nf; omega)
  exact ⟨le_two_pow_of_le (qB_le d) (by omega), le_two_pow_of_le (kD_le d) (by omega),
    le_two_pow_of_le (kNorm_le d) (by omega), le_two_pow_of_le hs (by nlinarith)⟩

theorem triple_setupConstants {l : ℕ} (hf : ConstantInput d l Q base F)
    (hQ : 2 ^ (4 * (d + 4) ^ 2) ≤ Q) :
    Triple Q base setupConstants F (fun σ => F σ ∧ ConstantValues d l σ) (1500 + d * d * 110) := by
  obtain ⟨hqB, hkD, hkN, hsg⟩ := constant_le d
  have hα : 1 ≤ alphaB d := Nat.one_le_two_pow
  have ht : 1 ≤ B0180.tau d := one_le_tau d
  have hp : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have hdd : d * d + 1 ≤ 2 ^ (4 * (d + 4) ^ 2) :=
    (Nat.lt_two_pow_self (n := d * d + 1)).le.trans (Nat.pow_le_pow_right (by norm_num)
      (by nlinarith))
  have eq : qB d = alphaB d * B0180.tau d * (1 + 2 * 2 ^ d) := by
    unfold qB; rw [pow_succ]; ring
  have ek : kD d = alphaB d * B0180.tau d * (1 + 3 * 2 ^ d) := by unfold kD; ring
  have en : kNorm d = alphaB d * (B0180.tau d +
      2 ^ d * (3 * c0B d + 6 * c1B d + B0180.tau d) + 2 ^ d * B0180.tau d) := by
    unfold kNorm kX; ring
  have es : sgB d = 3 * 2 ^ d * B0180.tau d := rfl
  have hαQ : alphaB d ≤ Q := by
    have : alphaB d ≤ qB d := by
      rw [eq]; nlinarith [Nat.mul_le_mul hα ht]
    omega
  have pow := triple_mulPower (F := F) (Q := Q) (base := base) (u := 1) (v := 2)
    (e := inputDim * inputDim + 1) (show 169 ≠ 171 by decide) (hf.vars 169 (by omega))
    (hf.vars 171 (by omega)) (fun _ _ => Term.val_ofNat 1) (fun _ _ => Term.val_ofNat 2)
    (fun σ h => Term.val_add_nat (Term.val_mul_nat (hf.dim σ h) (hf.dim σ h) (by omega))
      (Term.val_ofNat 1) (by omega)) (by decide) (by rw [one_mul]; exact hαQ)
  rw [one_mul] at pow
  let G1 := fun σ => F σ ∧ σ.arrays 1 169 = (alphaB d : ℕ)
  have e169 : ∀ σ, G1 σ → (Term.var 169).val Q base σ = (alphaB d : ℕ) := fun σ h => h.2
  have e12 : ∀ σ, G1 σ → (Term.var 12).val Q base σ = (2 ^ d : ℕ) := fun σ h => hf.pow σ h.1
  have e30 : ∀ σ, G1 σ → (Term.var 30).val Q base σ = (B0180.tau d : ℕ) :=
    fun σ h => hf.tau σ h.1
  have e33 : ∀ σ, G1 σ → (Term.var 33).val Q base σ = (c0B d : ℕ) := fun σ h => hf.c0 σ h.1
  have e34 : ∀ σ, G1 σ → (Term.var 34).val Q base σ = (c1B d : ℕ) := fun σ h => hf.c1 σ h.1
  have hat : alphaB d * B0180.tau d ≤ qB d := by
    rw [eq]; exact Nat.le_mul_of_pos_right _ (by omega)
  have v1 : ∀ σ, G1 σ → (Term.var 169 * .var 30 * (1 + 2 * .var 12)).val Q base σ = qB d := by
    intro σ h
    have hx : 1 + 2 * 2 ^ d ≤ qB d := by
      rw [eq]; exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega))
    rw [eq]
    exact Term.val_mul_nat (Term.val_mul_nat (e169 σ h) (e30 σ h) (by omega))
      (Term.val_add_nat (Term.val_ofNat 1) (Term.val_mul_nat (Term.val_ofNat 2) (e12 σ h)
        (by omega)) (by omega)) (by rw [← eq]; omega)
  have v2 : ∀ σ, G1 σ → (Term.var 169 * .var 30 * (1 + 3 * .var 12)).val Q base σ = kD d := by
    intro σ h
    have hat' : alphaB d * B0180.tau d ≤ kD d := by
      rw [ek]; exact Nat.le_mul_of_pos_right _ (by omega)
    have hx : 1 + 3 * 2 ^ d ≤ kD d := by
      rw [ek]; exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega))
    rw [ek]
    exact Term.val_mul_nat (Term.val_mul_nat (e169 σ h) (e30 σ h) (by omega))
      (Term.val_add_nat (Term.val_ofNat 1) (Term.val_mul_nat (Term.val_ofNat 3) (e12 σ h)
        (by omega)) (by omega)) (by rw [← ek]; omega)
  have v3 : ∀ σ, G1 σ → (Term.var 169 *
      (.var 30 + .var 12 * (3 * .var 33 + 6 * .var 34 + .var 30) + .var 12 * .var 30)).val Q base σ
        = kNorm d := by
    intro σ h
    obtain ⟨S, hS⟩ : ∃ S, S = B0180.tau d +
        2 ^ d * (3 * c0B d + 6 * c1B d + B0180.tau d) + 2 ^ d * B0180.tau d :=
      ⟨_, rfl⟩
    have hk : kNorm d = alphaB d * S := by rw [en, hS]
    have hSQ : S ≤ Q := by
      have := Nat.le_mul_of_pos_left S (show 0 < alphaB d by omega)
      omega
    have hY : 3 * c0B d + 6 * c1B d + B0180.tau d ≤
        2 ^ d * (3 * c0B d + 6 * c1B d + B0180.tau d) := Nat.le_mul_of_pos_left _ hp
    rw [hk]
    refine Term.val_mul_nat (e169 σ h) ?_ (by omega)
    rw [hS]
    refine Term.val_add_nat (Term.val_add_nat (e30 σ h) (Term.val_mul_nat (e12 σ h)
      (Term.val_add_nat (Term.val_add_nat (Term.val_mul_nat (Term.val_ofNat 3) (e33 σ h)
        (by omega)) (Term.val_mul_nat (Term.val_ofNat 6) (e34 σ h) (by omega)) (by omega))
        (e30 σ h) (by omega)) (by omega)) (by omega)) (Term.val_mul_nat (e12 σ h) (e30 σ h)
          (by omega)) (by omega)
  have v4 : ∀ σ, G1 σ → (3 * Term.var 12 * .var 30).val Q base σ = sgB d := by
    intro σ h
    have h1 : 3 * 2 ^ d ≤ sgB d := by rw [es]; exact Nat.le_mul_of_pos_right _ (by omega)
    rw [es]
    exact Term.val_mul_nat (Term.val_mul_nat (Term.val_ofNat 3) (e12 σ h) (by omega))
      (e30 σ h) (by rw [← es]; omega)
  have w : ∀ (τ : State) (k : ℕ) (v : ℤ), k = 140 ∨ k = 163 ∨ (166 ≤ k ∧ k ≤ 168) →
      G1 τ → G1 (τ.write 1 k v) := fun τ k v hk h =>
    ⟨hf.vars k (by omega) τ v h.1, (write_var_ne (by omega) v).trans h.2⟩
  let P2 := fun σ => G1 σ ∧ σ.arrays 1 167 = qB d
  let P3 := fun σ => P2 σ ∧ σ.arrays 1 163 = kD d
  let P4 := fun σ => P3 σ ∧ σ.arrays 1 166 = kNorm d
  let P5 := fun σ => P4 σ ∧ σ.arrays 1 168 = sgB d
  have a1 : Triple Q base (.assign 167 (.var 169 * .var 30 * (1 + 2 * .var 12))) G1 P2 200 :=
    (Triple.assign fun σ h => ⟨w σ _ _ (by omega) h, by rw [write_var_self, v1 σ h]⟩).mono
      (fun _ h => h) (fun _ h => h) (by simp [Expression.length])
  have a2 : Triple Q base (.assign 163 (.var 169 * .var 30 * (1 + 3 * .var 12))) P2 P3 200 :=
    (Triple.assign fun σ h => ⟨⟨w σ _ _ (by omega) h.1, (write_var_ne (by decide) _).trans h.2⟩,
      by rw [write_var_self, v2 σ h.1]⟩).mono (fun _ h => h) (fun _ h => h)
      (by simp [Expression.length])
  have a3 : Triple Q base (.assign 166 (.var 169 *
      (.var 30 + .var 12 * (3 * .var 33 + 6 * .var 34 + .var 30) + .var 12 * .var 30))) P3 P4
      400 :=
    (Triple.assign fun σ h => ⟨⟨⟨w σ _ _ (by omega) h.1.1,
      (write_var_ne (by decide) _).trans h.1.2⟩, (write_var_ne (by decide) _).trans h.2⟩,
      by rw [write_var_self, v3 σ h.1.1]⟩).mono (fun _ h => h) (fun _ h => h)
      (by simp [Expression.length])
  have a4 : Triple Q base (.assign 168 (3 * .var 12 * .var 30)) P4 P5 200 :=
    (Triple.assign fun σ h => ⟨⟨⟨⟨w σ _ _ (by omega) h.1.1.1,
      (write_var_ne (by decide) _).trans h.1.1.2⟩, (write_var_ne (by decide) _).trans h.1.2⟩,
      (write_var_ne (by decide) _).trans h.2⟩, by rw [write_var_self, v4 σ h.1.1.1]⟩).mono
      (fun _ h => h) (fun _ h => h) (by simp [Expression.length])
  have a5 : Triple Q base (.assign 140 (.var 80)) P5 (fun σ => F σ ∧ ConstantValues d l σ) 20 :=
    (Triple.assign fun σ h => ⟨(w σ _ _ (by omega) h.1.1.1.1).1,
      (write_var_ne (by decide) _).trans h.1.1.1.2, (write_var_ne (by decide) _).trans h.1.1.2,
      (write_var_ne (by decide) _).trans h.1.2, (write_var_ne (by decide) _).trans h.2,
      by rw [write_var_self, Term.val_var]; exact hf.level σ h.1.1.1.1.1⟩).mono
      (fun _ h => h) (fun _ h => h) (by simp [Expression.length])
  refine (pow.seq (a1.seq (a2.seq (a3.seq (a4.seq a5))))).mono (fun _ h => h) (fun _ h => h) ?_
  simp only [inputDim, Term.toExpression_input, Term.toExpression_ofNat,
    Term.toExpression_mul, Term.toExpression_add, Expression.length, length_systemCell,
    length_wrapExpression]
  nlinarith

end B0180.Ram
