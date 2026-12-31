module

public import B0195.Expansion.Basic
public import GroupApproximation.Kazhdan.KazhdanFixedSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

namespace B0195

open Finset GroupApproximation GroupApproximation.KazhdanFixedSpace
open scoped Pointwise symmDiff

variable {K X : Type} [Group K] [MulAction K X] [Fintype X]

noncomputable def permutationRepresentation :
    K →* (EuclideanSpace ℝ X ≃ₗᵢ[ℝ] EuclideanSpace ℝ X) where
  toFun k := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (MulAction.toPerm k)
  map_one' := by
    refine LinearIsometryEquiv.ext fun f => ?_
    ext x
    show f ((1 : K)⁻¹ • x) = f x
    rw [inv_one, one_smul]
  map_mul' k k' := by
    refine LinearIsometryEquiv.ext fun f => ?_
    ext x
    show f ((k * k')⁻¹ • x) = f (k'⁻¹ • k⁻¹ • x)
    rw [mul_inv_rev, mul_smul]

theorem permutationRepresentation_apply (k : K) (f : EuclideanSpace ℝ X) (x : X) :
    permutationRepresentation k f x = f (k⁻¹ • x) :=
  rfl

def sumZeroSubmodule (X : Type) [Fintype X] : Submodule ℝ (EuclideanSpace ℝ X) where
  carrier := {f | ∑ x, f x = 0}
  add_mem' {a b} ha hb := by
    show ∑ x, (a + b) x = 0
    simp only [PiLp.add_apply, sum_add_distrib]
    rw [ha, hb, add_zero]
  zero_mem' := by
    show ∑ x, (0 : EuclideanSpace ℝ X) x = 0
    simp
  smul_mem' c f hf := by
    show ∑ x, (c • f) x = 0
    simp only [PiLp.smul_apply, smul_eq_mul, ← mul_sum]
    rw [hf, mul_zero]

theorem permutationRepresentation_mem (k : K) (f : EuclideanSpace ℝ X)
    (hf : f ∈ sumZeroSubmodule X) : permutationRepresentation k f ∈ sumZeroSubmodule X := by
  show ∑ x, permutationRepresentation k f x = 0
  simp only [permutationRepresentation_apply]
  exact (Equiv.sum_comp (MulAction.toPerm k⁻¹) (fun x => f x)).trans hf

noncomputable def sumZeroRepresentation :
    K →* (sumZeroSubmodule X ≃ₗᵢ[ℝ] sumZeroSubmodule X) :=
  restrictToInvariantSubspace (permutationRepresentation (K := K) (X := X)) (sumZeroSubmodule X)
    fun k f hf => permutationRepresentation_mem k f hf

theorem sumZeroRepresentation_noInvariant [MulAction.IsPretransitive K X] :
    IsKazhdanPair.HasNoInvariantVectors K (sumZeroRepresentation (K := K) (X := X)) := by
  intro y hy
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · apply Subtype.ext
    ext x
    exact isEmptyElim x
  have hconst : ∀ x, (y : EuclideanSpace ℝ X) x = (y : EuclideanSpace ℝ X) x₀ := by
    intro x
    obtain ⟨k, rfl⟩ := MulAction.exists_smul_eq K x₀ x
    have := congrArg (fun u : sumZeroSubmodule X => (u : EuclideanSpace ℝ X) x₀) (hy k⁻¹)
    simp only [sumZeroRepresentation, restrictToInvariantSubspace_apply,
      permutationRepresentation_apply, inv_inv] at this
    exact this
  have hsum : ∑ x, (y : EuclideanSpace ℝ X) x = 0 := y.2
  simp only [hconst, sum_const, card_univ, nsmul_eq_mul] at hsum
  have hc : (y : EuclideanSpace ℝ X) x₀ = 0 := by
    have : Nonempty X := ⟨x₀⟩
    have hpos : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
    rcases mul_eq_zero.1 hsum with h | h
    · exact absurd h hpos.ne'
    · exact h
  apply Subtype.ext
  ext x
  rw [hconst, hc]
  rfl

theorem kazhdan_expansion [MulAction.IsPretransitive K X] {Q : Finset K} {ε : ℝ}
    (hQ : IsKazhdanPair.{0, 0} K Q ε) (B : Set X) :
    ε ^ 2 * (B.ncard : ℝ) * (Bᶜ.ncard : ℝ) ≤
      (Fintype.card X : ℝ) * ∑ q ∈ Q, (((q • B) ∆ B).ncard : ℝ) := by
  classical
  rcases isEmpty_or_nonempty X with hX | hX
  · simp [Set.eq_empty_of_isEmpty]
  have hn : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hnc := Set.ncard_add_ncard_compl B
  rw [Nat.card_eq_fintype_card] at hnc
  set n : ℝ := (Fintype.card X : ℝ) with hndef
  set b : ℝ := (B.ncard : ℝ) with hbdef
  have hbc : (Bᶜ.ncard : ℝ) = n - b := by
    rw [hndef, hbdef, ← hnc]
    push_cast
    ring
  have hS : 0 ≤ ∑ q ∈ Q, (((q • B) ∆ B).ncard : ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
  let v : EuclideanSpace ℝ X := WithLp.toLp 2 fun x => (if x ∈ B then (1 : ℝ) else 0) - b / n
  have hvx : ∀ x, v x = (if x ∈ B then (1 : ℝ) else 0) - b / n := fun _ => rfl
  have hv : v ∈ sumZeroSubmodule X := by
    show ∑ x, v x = 0
    simp only [hvx, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
    rw [sum_ite_mem, ← hbdef, ← hndef]
    field_simp
    ring
  have hnormv : ‖v‖ ^ 2 = b * (n - b) / n := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have : ∀ x, (v x) ^ 2 = if x ∈ B then (1 - b / n) ^ 2 else (b / n) ^ 2 := by
      intro x
      rw [hvx]
      split_ifs <;> ring
    simp only [this]
    rw [sum_ite_mem, ← hbdef, hbc]
    field_simp
    ring
  have hmove : ∀ q : K, ‖permutationRepresentation q v - v‖ ^ 2 =
      (((q • B) ∆ B).ncard : ℝ) := by
    intro q
    rw [EuclideanSpace.real_norm_sq_eq]
    have : ∀ x, ((permutationRepresentation q v - v) x) ^ 2 =
        if x ∈ (q • B) ∆ B then 1 else 0 := by
      intro x
      have hd : (permutationRepresentation q v - v) x =
          (if q⁻¹ • x ∈ B then (1 : ℝ) else 0) - (if x ∈ B then 1 else 0) := by
        rw [PiLp.sub_apply, permutationRepresentation_apply, hvx, hvx]
        ring
      rw [hd]
      by_cases h1 : q⁻¹ • x ∈ B <;> by_cases h2 : x ∈ B <;>
        simp [h1, h2, Set.mem_symmDiff, Set.mem_smul_set_iff_inv_smul_mem]
    simp only [this]
    rw [sum_ite_mem]
    simp
  have hsumm : ∀ q ∈ Q, ‖permutationRepresentation q v - v‖ ^ 2 ≤
      ∑ q ∈ Q, (((q • B) ∆ B).ncard : ℝ) := by
    intro q hq
    rw [hmove]
    exact single_le_sum (f := fun q => (((q • B) ∆ B).ncard : ℝ))
      (fun _ _ => Nat.cast_nonneg _) hq
  by_cases hv0 : (⟨v, hv⟩ : sumZeroSubmodule X) = 0
  · have h0 : v = 0 := congrArg Subtype.val hv0
    have : b * (n - b) / n = 0 := by rw [← hnormv, h0, norm_zero]; ring
    have hb : b * (n - b) = 0 := by
      rcases div_eq_zero_iff.1 this with h | h
      · exact h
      · exact absurd h hn.ne'
    rw [hbc, mul_assoc, hb, mul_zero]
    exact mul_nonneg hn.le hS
  · have : FiniteDimensional ℝ (sumZeroSubmodule X) := inferInstance
    have : CompleteSpace (sumZeroSubmodule X) := FiniteDimensional.completeSpace ℝ _
    obtain ⟨q, hq, hmv⟩ := hQ.exists_moved_mul_norm_of_noInvariant (E := sumZeroSubmodule X)
      sumZeroRepresentation
      sumZeroRepresentation_noInvariant ⟨v, hv⟩ hv0
    have e1 : ‖(⟨v, hv⟩ : sumZeroSubmodule X)‖ = ‖v‖ := rfl
    have e2 : ‖sumZeroRepresentation q ⟨v, hv⟩ - ⟨v, hv⟩‖ =
        ‖permutationRepresentation q v - v‖ := by
      rw [← Submodule.norm_coe, Submodule.coe_sub]
      rfl
    rw [e1, e2] at hmv
    have hε : 0 < ε := hQ.1
    have hsq : (ε * ‖v‖) ^ 2 ≤ ‖permutationRepresentation q v - v‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hmv 2
    have h3 : ε ^ 2 * (b * (n - b) / n) ≤ ∑ q ∈ Q, (((q • B) ∆ B).ncard : ℝ) := by
      rw [← hnormv]
      nlinarith [hsumm q hq]
    rw [hbc]
    have h4 := mul_le_mul_of_nonneg_left h3 hn.le
    have h5 : n * (ε ^ 2 * (b * (n - b) / n)) = ε ^ 2 * b * (n - b) := by
      field_simp
    linarith

end B0195
