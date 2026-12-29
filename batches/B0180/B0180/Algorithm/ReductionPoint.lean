module

public import B0180.Algorithm.VectorTable
public import B0180.Section.ReductionRange
public import B0180.Lattice.IntegerElim
import Mathlib.Tactic.Linarith

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

variable {d Q base B i offset : ℕ} [NeZero d] {Λ : AddSubgroup (Fin d → ℤ)}
variable {z : Fin d → ℤ} {F : State → Prop}

structure ReductionInput (Λ : AddSubgroup (Fin d → ℤ)) (i B offset : ℕ) (z : Fin d → ℤ)
    (Q base : ℕ) (F : State → Prop) : Prop where
  dim : ∀ σ, F σ → inputDim.val Q base σ = d
  start : ∀ σ, F σ → σ.arrays 1 103 = offset
  limit : ∀ σ, F σ → σ.arrays 1 104 = reductionLimit Λ i B
  radius : ∀ σ, F σ → σ.arrays 1 106 = ((reductionFactor d * B : ℕ) : ℤ)
  pivot : ∀ σ, F σ → σ.arrays 1 107 = (pv (cv Λ) i).1
  gen : ∀ σ, F σ → Slot d 18 (hv Λ i) σ
  arg : ∀ σ, F σ → Slot d 19 z σ
  table : ∀ σ, F σ → VectorTable 23 offset (reductionFactor d * B) (redS Λ i) σ
  v70 : VarStable F 70
  v101 : VarStable F 101
  v102 : VarStable F 102
  v105 : VarStable F 105
  a20 : ArrayStable F 20
  a21 : ArrayStable F 21
  a22 : ArrayStable F 22

structure ReductionBounds (d B offset Q : ℕ) : Prop where
  dim : d < Q
  radius : 2 * (reductionFactor d * B) + 1 ≤ Q
  size : (2 * (reductionFactor d * B) + 1) ^ d ≤ Q
  address : (offset + (2 * (reductionFactor d * B) + 1) ^ d) * d + d < Q

def translateTerm : Term :=
  .get 19 (.var 70) + (.var 104 - .var 105) * .get 18 (.var 70)

def reductionLookup : Command :=
  .seq (fillSlot 20 translateTerm) (lookupCommand 23 20 21)

omit [NeZero d] in
theorem reductionLimit_le_radius (Λ : AddSubgroup (Fin d → ℤ)) (i B : ℕ) :
    reductionLimit Λ i B ≤ reductionFactor d * B := by
  refine (reductionLimit_le Λ i B).trans (Nat.mul_le_mul_right _ ?_)
  have := Nat.le_mul_of_pos_left (kX d 1) (show 0 < 2 ^ d by positivity)
  unfold reductionFactor
  omega

theorem val_translateTerm (hf : ReductionInput Λ i B offset z Q base F)
    (hb : ReductionBounds d B offset Q) (ho : Out Λ (Wc Λ i)) (hz : nrm z ≤ B)
    {σ : State} (h : F σ) {m : ℕ} (hm : m < 2 * reductionLimit Λ i B + 1)
    (hm' : σ.arrays 1 105 = m) (t : Fin d) (ht : σ.arrays 1 70 = t.1) :
    translateTerm.val Q base σ =
      reductionPoint Λ i B z (2 * reductionLimit Λ i B - m) t := by
  let L := reductionLimit Λ i B
  let k := (L : ℤ) - m
  have hk : k.natAbs ≤ L := by unfold k L; omega
  have hq := hb.radius
  have hl := reductionLimit_le_radius Λ i B
  have hkq : |k| ≤ (Q : ℤ) := by rw [Int.abs_eq_natAbs]; unfold L at hk; omega
  have e : ((↑(2 * L - m : ℕ)) : ℤ) - L = k := by unfold k L; omega
  have he : k.natAbs * cl Λ i ≤ kX d 1 * B :=
    (Nat.le_div_iff_mul_le (one_le_cl Λ ho)).1 hk
  have hh : nrm (k • hv Λ i) ≤ reductionFactor d * B := by
    have hg : nrm (hv Λ i) ≤ 2 ^ d * cl Λ i :=
      (hv_spec ho).2.2.trans (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right (by decide) (lt_d_of_out Λ ho)))
    refine (nrm_zsmul_le _ _).trans ((Nat.mul_le_mul_left _ hg).trans ?_)
    unfold reductionFactor
    nlinarith [Nat.mul_le_mul_left (2 ^ d) he]
  have hmul : |k * hv Λ i t| ≤ (Q : ℤ) := by
    have h' := (natAbs_le_nrm (k • hv Λ i) t).trans hh
    rw [Pi.smul_apply, smul_eq_mul] at h'
    rw [Int.abs_eq_natAbs]
    omega
  have hadd : |z t + k * hv Λ i t| ≤ (Q : ℤ) := by
    have h' := (natAbs_le_nrm (z + k • hv Λ i) t).trans (reductionArgument_le ho hz hk)
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h'
    rw [Int.abs_eq_natAbs]
    omega
  have he19 := (Term.val_get_nat (Q := Q) (base := base) 19 (Term.val_var_nat ht)
    (t.2.trans hb.dim)).trans (hf.arg σ h t)
  have he18 := (Term.val_get_nat (Q := Q) (base := base) 18 (Term.val_var_nat ht)
    (t.2.trans hb.dim)).trans (hf.gen σ h t)
  unfold reductionPoint
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e]
  exact val_add_int he19 (val_mul_int (val_sub_int (Term.val_var_nat (hf.limit σ h))
    (Term.val_var_nat hm') hkq) he18 hmul) hadd

theorem triple_reductionLookup (hf : ReductionInput Λ i B offset z Q base F)
    (hb : ReductionBounds d B offset Q) (ho : Out Λ (Wc Λ i)) (hz : nrm z ≤ B)
    {m : ℕ} (hm : m < 2 * reductionLimit Λ i B + 1) :
    Triple Q base reductionLookup (fun σ => F σ ∧ σ.arrays 1 105 = m)
      (fun σ => F σ ∧ Slot d 21
        (redS Λ i (reductionPoint Λ i B z (2 * reductionLimit Λ i B - m))) σ)
      (300 + d * 1000) := by
  let w := reductionPoint Λ i B z (2 * reductionLimit Λ i B - m)
  have tr := triple_fillSlot (a := 20) (u := translateTerm) (w := w)
    (hf.v70.and (varStable_var (k' := 105) (by decide) (m : ℤ)))
    (hf.a20.and (arrayStable_var _ _ _)) (fun σ h => hf.dim σ h.1)
    (fun σ h => val_translateTerm hf hb ho hz h.1 hm h.2) hb.dim
  have read := triple_lookup (a := 23) (b := 20) (c := 21) (w := w)
    (hf.v70.and (varStable_slot _ _ _)) (hf.v101.and (varStable_slot _ _ _))
    (hf.v102.and (varStable_slot _ _ _)) (hf.a21.and (arrayStable_slot (by decide) _))
    (fun σ h => hf.dim σ h.1) (fun σ h => hf.start σ h.1) (fun σ h => hf.radius σ h.1)
    (fun σ h => hf.table σ h.1) (fun _ h => h.2)
    (reductionPoint_le ho hz (by omega)) hb.dim hb.radius hb.address hb.size
  refine (tr.seq (read.mono (fun _ h => ⟨h.1.1, h.2⟩) (fun _ h => h) le_rfl)).mono
    (fun _ h => h) (fun _ h => ⟨h.1.1, h.2⟩) ?_
  simp only [translateTerm, Term.toExpression_add, Term.toExpression_mul,
    Term.toExpression_sub, Term.toExpression_get, Term.toExpression_var,
    Expression.length, length_systemCell, length_wrapExpression]
  omega

end B0180.Ram
