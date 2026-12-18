module

public import B0021.Statements.Basic
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Equiv.Basic

@[expose] public section

namespace B0021

open Statements Finset

noncomputable section

variable {K : Type*} [CommSemiring K] {ι κ μ : Type*}

def reindex (e : ι ≃ κ) (S : Tensor ι K) : Tensor κ K := fun y => S fun i => e.symm (y i)

def kronFamily {m : ℕ} (B : Fin m → Tensor ι K) : Tensor (Fin m → ι) K :=
  fun x => ∏ j, B j fun i => x i j

theorem relabel_tensorPower (π : Equiv.Perm (Fin 4)) (S : Tensor ι K) (m : ℕ) :
    relabel π (tensorPower S m) = tensorPower (relabel π S) m := rfl

set_option linter.unusedSectionVars false in
theorem relabel_relabel (π σ : Equiv.Perm (Fin 4)) (S : Tensor ι K) :
    relabel π (relabel σ S) = relabel (π * σ) S := rfl

set_option linter.unusedSectionVars false in
theorem relabel_one (S : Tensor ι K) : relabel 1 S = S := rfl

theorem castTensor_tensorPower (L : Type*) [CommSemiring L] (S : Tensor ι ℕ) (m : ℕ) :
    castTensor L (tensorPower S m) = tensorPower (castTensor L S) m := by
  funext x
  simp only [castTensor, tensorPower, Nat.cast_prod]

theorem castTensor_relabel (L : Type*) [CommSemiring L] (π : Equiv.Perm (Fin 4))
    (S : Tensor ι ℕ) : castTensor L (relabel π S) = relabel π (castTensor L S) := rfl

variable [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype κ] in
private theorem restricts_of_comp (S : Tensor ι K) {T : Tensor κ K} (f : Fin 4 → κ → ι)
    (hT : ∀ y, T y = S fun i => f i (y i)) : Restricts S T := by
  classical
  refine ⟨fun i y x => if x = f i y then 1 else 0, fun y => ?_⟩
  rw [hT y, Fintype.sum_eq_single (fun i => f i (y i))]
  · simp
  · intro x hx
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    rw [Finset.prod_eq_zero (mem_univ i) (by simp [hi]), zero_mul]

set_option linter.unusedSectionVars false in
theorem restricts_trans {S : Tensor ι K} {T : Tensor κ K} {U : Tensor μ K}
    (h₁ : Restricts S T) (h₂ : Restricts T U) : Restricts S U := by
  classical
  obtain ⟨A, hA⟩ := h₁
  obtain ⟨B, hB⟩ := h₂
  refine ⟨fun i z x => ∑ y, B i z y * A i y x, fun z => ?_⟩
  simp_rw [Fintype.prod_sum, Finset.sum_mul]
  rw [Finset.sum_comm, hB z]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [hA y, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.prod_mul_distrib, mul_assoc]

set_option linter.unusedSectionVars false in
theorem restricts_reindex (e : ι ≃ κ) (S : Tensor ι K) : Restricts S (reindex e S) :=
  restricts_of_comp S (fun _ => e.symm) fun _ => rfl

set_option linter.unusedSectionVars false in
theorem restricts_of_reindex (e : ι ≃ κ) (S : Tensor ι K) : Restricts (reindex e S) S :=
  restricts_of_comp (reindex e S) (fun _ => e) fun y => by simp [reindex]

set_option linter.unusedSectionVars false in
theorem restricts_relabel (π : Equiv.Perm (Fin 4)) {S : Tensor ι K} {T : Tensor κ K}
    (h : Restricts S T) : Restricts (relabel π S) (relabel π T) := by
  obtain ⟨A, hA⟩ := h
  refine ⟨fun i => A (π.symm i), fun y => ?_⟩
  simp only [relabel]
  rw [hA]
  refine Fintype.sum_equiv (Equiv.arrowCongr π (Equiv.refl ι)) _ _ fun x => ?_
  congr 1
  · exact Fintype.prod_equiv π _ _ fun i => by simp
  · congr 1
    funext i
    simp

set_option linter.unusedSectionVars false in
theorem restricts_cast (L : Type*) [CommSemiring L] {S : Tensor ι ℕ} {T : Tensor κ ℕ}
    (h : Restricts S T) : Restricts (castTensor L S) (castTensor L T) := by
  obtain ⟨A, hA⟩ := h
  refine ⟨fun i y x => (A i y x : L), fun y => ?_⟩
  simp only [castTensor, hA y, Nat.cast_sum, Nat.cast_mul, Nat.cast_prod]

set_option linter.unusedSectionVars false in
theorem le_conversionRate {S : Tensor ι K} {T : Tensor κ K} {m h : ℕ} (hm : 0 < m)
    (hr : Restricts (tensorPower S m) (tensorPower T h)) :
    (h : ENNReal) / (m : ENNReal) ≤ conversionRate S T := by
  unfold conversionRate
  exact le_iSup_of_le m (le_iSup_of_le h (le_iSup_of_le hm (le_iSup_of_le hr le_rfl)))

set_option linter.unusedSectionVars false in
theorem conversionRate_le {S : Tensor ι K} {T : Tensor κ K} {a b : ℕ} (ha : 0 < a)
    (hb : ∀ m h, Restricts (tensorPower S m) (tensorPower T h) → a * h ≤ b * m) :
    conversionRate S T ≤ (b : ENNReal) / (a : ENNReal) := by
  unfold conversionRate
  refine iSup_le fun m => iSup_le fun h => iSup_le fun hm => iSup_le fun hr => ?_
  have key : ((a * h : ℕ) : ENNReal) ≤ ((b * m : ℕ) : ENNReal) := by
    exact_mod_cast hb m h hr
  have ha0 : (a : ENNReal) ≠ 0 := by exact_mod_cast ha.ne'
  have hm0 : (m : ENNReal) ≠ 0 := by exact_mod_cast hm.ne'
  push_cast at key
  rw [← ENNReal.mul_div_mul_right (h : ENNReal) m ha0 (ENNReal.natCast_ne_top a),
    ← ENNReal.mul_div_mul_right (b : ENNReal) a hm0 (ENNReal.natCast_ne_top m),
    mul_comm (m : ENNReal), mul_comm (h : ENNReal)]
  exact ENNReal.div_le_div_right key _

end

end B0021
