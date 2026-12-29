module

public import B0180.Algorithm.HeightSearch
public import B0180.Algorithm.Power
import Mathlib.Tactic.Linarith

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

variable {d n Q base : ℕ} [NeZero d] {s : Fin d → Equiv.Perm (Fin n)}
variable {Λ : AddSubgroup (Fin d → ℤ)} {x : Fin n} {i R : ℕ} {F : State → Prop}

structure HeightInput (s : Fin d → Equiv.Perm (Fin n)) (Λ : AddSubgroup (Fin d → ℤ))
    (x : Fin n) (i : ℕ) (F : State → Prop) : Prop where
  base : ∀ σ, F σ → BaseFrame s σ
  center : ∀ σ, F σ → σ.arrays 1 50 = (x.1 : ℤ)
  index : ∀ σ, F σ → σ.arrays 1 80 = i
  tables : ∀ σ, F σ → Tables Λ (i + 1) σ
  vars : ∀ k, 51 ≤ k → k ≤ 99 → k ≠ 80 → k ≠ 87 → k ≠ 88 → VarStable F k
  arrays : ∀ a, 9 ≤ a → a ≤ 11 → ArrayStable F a

def heightRadiusCommand : Command :=
  .seq (.seq (loadRow 12 10 80) (normCommand 10))
    (mulPower 90 99 (.var 72) 2 (.var 80 + 1))

theorem triple_heightRadius (hf : HeightInput s Λ x i F) (hb : Sizes d n Q base)
    (ho : Out Λ (Wc Λ i)) (hdQ : d * d + d < Q) (hQ : heightRadius Λ i ≤ Q) :
    Triple Q base heightRadiusCommand F
      (fun σ => F σ ∧ σ.arrays 1 90 = heightRadius Λ i) (300 + d * 600) := by
  have hid := lt_d_of_out Λ ho
  have hd := fun σ h => val_inputDim (hf.base σ h).1 hb
  have h70 := hf.vars 70 (by decide) (by decide) (by decide) (by decide) (by decide)
  have load := triple_loadRow (j := 12) (w := cv Λ i)
    h70 (hf.arrays 10 (by decide) (by decide)) hd hf.index
    (fun σ h => (hf.tables σ h).1 i (Nat.lt_succ_self _)) hid hdQ
  have v : ∀ k, 70 ≤ k → k ≤ 73 → VarStable (fun σ => F σ ∧ Slot d 10 (cv Λ i) σ) k :=
    fun k h1 h2 => (hf.vars k (by omega) (by omega) (by omega) (by omega)
      (by omega)).and (varStable_slot _ _ _)
  have hcl : nrm (cv Λ i) ≤ Q :=
    (Nat.le_mul_of_pos_left _ (show 0 < 2 ^ (i + 1) by positivity)).trans hQ
  have norm := triple_norm (w := cv Λ i) (a := 10)
    (v 70 (by decide) (by decide)) (v 72 (by decide) (by decide)) (v 73 (by decide) (by decide))
    (fun σ h => hd σ h.1) (fun _ h => h.2) (fun t => by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast (natAbs_le_nrm (cv Λ i) t).trans hcl) (by omega)
  let G := fun σ => F σ ∧ σ.arrays 1 72 = (cl Λ i : ℤ)
  have g : ∀ k, 90 ≤ k → k ≤ 99 → VarStable G k :=
    fun k h1 h2 => (hf.vars k (by omega) h2 (by omega) (by omega)
      (by omega)).and (varStable_var (by omega) _)
  have pow := triple_mulPower (Q := Q) (base := base)
    (u := .var 72) (v := 2) (e := .var 80 + 1) (a := cl Λ i)
    (b := 2) (N := i + 1) (show 90 ≠ 99 by decide)
    (g 90 (by decide) (by decide)) (g 99 (by decide) (by decide))
    (fun σ h => Term.val_var_nat h.2) (fun _ _ => Term.val_ofNat 2)
    (fun σ h => Term.val_add_nat (Term.val_var_nat (hf.index σ h.1)) (Term.val_ofNat 1)
      (by omega)) (by decide) (by rw [Nat.mul_comm]; exact hQ)
  have pre := (load.seq norm).mono (R' := G)
    (fun _ h => h) (fun _ h => ⟨h.1.1, h.2⟩) le_rfl
  refine (pre.seq pow).mono (fun _ h => h) (fun σ h => ⟨h.1.1, ?_⟩) ?_
  · rw [h.2, Nat.mul_comm]
    rfl
  · simp only [Term.toExpression_add, Term.toExpression_var, Term.toExpression_ofNat,
      Expression.length, length_wrapExpression]
    omega

def heightSetup : Command :=
  .seq (.seq heightRadiusCommand boxSizeCommand) denominatorCommand

def HeightReady (F : State → Prop) (Λ : AddSubgroup (Fin d → ℤ)) (i R : ℕ) (σ : State) : Prop :=
  ((F σ ∧ σ.arrays 1 90 = R) ∧ σ.arrays 1 95 = ((2 * R + 1) ^ d : ℕ)) ∧
    σ.arrays 1 98 = elimDen (cv Λ) i

theorem triple_heightSetup (hf : HeightInput s Λ x i F) (hb : Sizes d n Q base)
    (ho : Out Λ (Wc Λ i)) (hr : R = heightRadius Λ i)
    (hdQ : d * d + d < Q) (hR : 2 * R + 1 ≤ Q) (hN : (2 * R + 1) ^ d ≤ Q)
    (hB : 2 * (elimBound R i * elimBound R i) ≤ Q) :
    Triple Q base heightSetup F (HeightReady F Λ i R) (500 + d * 1100) := by
  have hid := lt_d_of_out Λ ho
  have hd := fun σ h => val_inputDim (hf.base σ h).1 hb
  have hcl : cl Λ i ≤ R := by
    rw [hr]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have radius := triple_heightRadius hf hb ho hdQ (by omega)
  rw [← hr] at radius
  let G := fun σ => F σ ∧ σ.arrays 1 90 = R
  let H := fun σ => G σ ∧ σ.arrays 1 95 = ((2 * R + 1) ^ d : ℕ)
  have g : ∀ k, 95 ≤ k → k ≤ 99 → VarStable G k :=
    fun k h1 h2 => (hf.vars k (by omega) h2 (by omega) (by omega)
      (by omega)).and (varStable_var (by omega) _)
  have size := triple_boxSize (g 95 (by decide) (by decide)) (g 99 (by decide) (by decide))
    (fun σ h => hd σ h.1) (fun _ h => h.2) hR hN
  have den := triple_denominator (F := H) (i := i) (v := cv Λ)
    ((g 98 (by decide) (by decide)).and (varStable_var (by decide) _))
    ((g 99 (by decide) (by decide)).and (varStable_var (by decide) _))
    (fun σ h => hd σ h.1.1) (fun σ h => hf.index σ h.1.1)
    (fun σ h m hm => (hf.tables σ h.1.1).2.1 m (by omega))
    (fun σ h m hm => (hf.tables σ h.1.1).2.2 m (by omega))
    hid.le hdQ ((one_le_cl Λ ho).trans hcl)
    (fun m hm => (cl_mono Λ hm.le ho).trans hcl)
    (by nlinarith [Nat.le_mul_self (elimBound R i)])
  exact ((radius.seq size).seq den).mono (fun _ h => h) (fun _ h => h) (by omega)

end B0180.Ram
