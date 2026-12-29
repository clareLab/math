module

public import B0180.Algorithm.TableLoop
public import B0180.Algorithm.Power
public import B0180.Algorithm.HeightLoop
import Mathlib.Tactic.GCongr

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

variable {d B Q base i : ℕ} {F : State → Prop}

def rowCount (d B i : ℕ) := (2 * reductionRadius d B i + 1) ^ d

def tableOffset (d B i : ℕ) := i * rowCount d B 0

theorem reductionFactor_pos (d : ℕ) : 0 < reductionFactor d := by
  unfold reductionFactor
  omega

theorem radius_le_initial (d B i : ℕ) :
    reductionRadius d B i ≤ reductionRadius d B 0 :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (reductionFactor_pos d) (by omega))

theorem rowCount_le (d B i : ℕ) : rowCount d B i ≤ rowCount d B 0 := by
  unfold rowCount
  have := radius_le_initial d B i
  gcongr

theorem offset_succ (d B i : ℕ) :
    tableOffset d B (i + 1) = tableOffset d B i + rowCount d B 0 := by
  unfold tableOffset
  rw [Nat.succ_mul]

structure ReductionSizes (d B Q : ℕ) : Prop where
  dim : d * d + d < Q
  radius : 2 * reductionRadius d B 0 + 1 ≤ Q
  address : tableOffset d B (d + 1) * d + d < Q

theorem ReductionSizes.bounds (hq : ReductionSizes d B Q) (hi : i ≤ d) :
    TableBounds d (reductionRadius d B i) (tableOffset d B i) Q := by
  have hd := hq.dim
  have hr := hq.radius
  have hi' := radius_le_initial d B i
  refine ⟨by omega, by omega, lt_of_le_of_lt ?_ hq.address⟩
  have he : tableOffset d B i + rowCount d B i ≤ tableOffset d B (d + 1) :=
    (Nat.add_le_add_left (rowCount_le d B i) _).trans (by
      rw [← offset_succ]
      exact Nat.mul_le_mul_right _ (by omega))
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ he) _

theorem ReductionSizes.previous (hq : ReductionSizes d B Q) (hi : i < d) :
    ReductionBounds d (reductionRadius d B (i + 1)) (tableOffset d B i) Q := by
  have hb := hq.bounds hi.le
  have hN : rowCount d B i ≤ Q := by
    have h1 := hb.address
    change (tableOffset d B i + rowCount d B i) * d + d < Q at h1
    have h2 := Nat.le_mul_of_pos_right (tableOffset d B i + rowCount d B i)
      (show 0 < d by omega)
    omega
  constructor
  · exact hb.dim
  · rw [← reductionRadius_succ hi]
    exact hb.radius
  · rw [← reductionRadius_succ hi]
    exact hN
  · rw [← reductionRadius_succ hi]
    exact hb.address

structure TableParameters (d B Q base : ℕ) (F : State → Prop) : Prop where
  dim : ∀ σ, F σ → inputDim.val Q base σ = d
  factor : ∀ σ, F σ → σ.arrays 1 113 = reductionFactor d
  bound : ∀ σ, F σ → σ.arrays 1 114 = B
  stride : ∀ σ, F σ → σ.arrays 1 115 = rowCount d B 0
  vars : ∀ k, 109 ≤ k → k ≤ 111 ∨ k = 116 ∨ k = 117 → VarStable F k

def tableParameters : Command :=
  .seq (.seq (.assign 109 (.var 116 * .var 115))
    (mulPower 110 117 (.var 114) (.var 113) (inputDim - .var 116)))
    (mulPower 111 117 1 (radix (.var 110)) inputDim)

def TablePosition (d B i : ℕ) (σ : State) : Prop :=
  σ.arrays 1 109 = tableOffset d B i ∧ σ.arrays 1 110 = reductionRadius d B i ∧
    σ.arrays 1 111 = rowCount d B i

theorem triple_tableParameters [NeZero d] (hf : TableParameters d B Q base F)
    (hq : ReductionSizes d B Q) (hi : i ≤ d) :
    Triple Q base tableParameters (fun σ => F σ ∧ σ.arrays 1 116 = i)
      (fun σ => F σ ∧ TablePosition d B i σ) (300 + d * 400) := by
  have hd := (hq.bounds hi).dim
  have hr := (hq.bounds hi).radius
  have ha := (hq.bounds hi).address
  change (tableOffset d B i + rowCount d B i) * d + d < Q at ha
  have h1 := Nat.le_mul_of_pos_right (tableOffset d B i + rowCount d B i) (NeZero.pos d)
  let G := fun σ => (F σ ∧ σ.arrays 1 116 = i) ∧ σ.arrays 1 109 = tableOffset d B i
  have init : Triple Q base (.assign 109 (.var 116 * .var 115))
      (fun σ => F σ ∧ σ.arrays 1 116 = i) G 60 := by
    refine (Triple.assign fun σ h => ?_).mono (fun _ h => h) (fun _ h => h)
      (by simp [Expression.length])
    refine ⟨⟨hf.vars 109 (by decide) (by decide) σ _ h.1,
      (write_var_ne (by decide) _).trans h.2⟩, ?_⟩
    rw [write_var_self]
    exact Term.val_mul_nat (Term.val_var_nat h.2) (Term.val_var_nat (hf.stride σ h.1))
      (by change tableOffset d B i ≤ Q; omega)
  have gs : ∀ k, k = 110 ∨ k = 111 ∨ k = 117 → VarStable G k :=
    fun k hk => ((hf.vars k (by omega) (by omega)).and
      (varStable_var (by omega) _)).and (varStable_var (by omega) _)
  have rp := triple_mulPower (u := .var 114) (v := .var 113) (e := inputDim - .var 116)
    (show 110 ≠ 117 by decide) (gs 110 (by decide)) (gs 117 (by decide))
    (fun σ h => Term.val_var_nat (hf.bound σ h.1.1))
    (fun σ h => Term.val_var_nat (hf.factor σ h.1.1))
    (fun σ h => Term.val_sub_nat (hf.dim σ h.1.1) (Term.val_var_nat h.1.2) hi hd.le)
    (reductionFactor_pos d)
    (by rw [Nat.mul_comm]; change reductionRadius d B i ≤ Q; omega)
  rw [Nat.mul_comm B] at rp
  let H := fun σ => G σ ∧ σ.arrays 1 110 = reductionRadius d B i
  have size := triple_mulPower (F := H) (u := 1) (v := radix (.var 110)) (e := inputDim)
    (show 111 ≠ 117 by decide) ((gs 111 (by decide)).and (varStable_var (by decide) _))
    ((gs 117 (by decide)).and (varStable_var (by decide) _)) (fun _ _ => Term.val_ofNat 1)
    (fun _ h => val_radix (Term.val_var_nat h.2) hr) (fun σ h => hf.dim σ h.1.1.1)
    (by omega) (by rw [one_mul]; change rowCount d B i ≤ Q; omega)
  rw [one_mul] at size
  refine ((init.seq rp).seq size).mono (fun _ h => h)
    (fun σ h => ⟨h.1.1.1.1, h.1.1.2, h.1.2, h.2⟩) ?_
  simp only [inputDim, radix, Term.toExpression_add, Term.toExpression_mul,
    Term.toExpression_sub, Term.toExpression_input, Term.toExpression_ofNat,
    Term.toExpression_var, Expression.length, length_systemCell, length_wrapExpression]
  omega

end B0180.Ram
