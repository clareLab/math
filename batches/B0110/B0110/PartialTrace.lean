module

public import B0110.ExplicitState

@[expose] public section

namespace B0110

open Matrix B0042 B0042.Statements Statements
open scoped ComplexOrder

noncomputable section

section PartialTrace

variable {κ : Type} [Fintype κ] [DecidableEq κ] {d : κ → ℕ}

theorem trace_mul_tensorOne (S : Finset κ) (ρ : Matrix (Idx d) (Idx d) ℂ)
    (B : Matrix (IdxIn d S) (IdxIn d S) ℂ) :
    (ρ * tensorOne S B).trace = (reducedMatrix S ρ * B).trace := by
  have h1 : ∀ x : Idx d, ∑ z, ρ x z * tensorOne S B z x =
      ∑ u' : IdxIn d S, ρ x (join S u' (projOut S x)) * B u' (projIn S x) := by
    intro x
    rw [← (idxEquiv S).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u' _ => ?_
    rw [Finset.sum_eq_single_of_mem (projOut S x) (Finset.mem_univ _)]
    · simp [idxEquiv_apply, Statements.tensorOne, projIn_join, projOut_join]
    · intro v _ hv
      simp [idxEquiv_apply, Statements.tensorOne, projOut_join, hv]
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, h1, reducedMatrix, Finset.sum_mul]
  rw [← (idxEquiv S).sum_comp, Fintype.sum_prod_type]
  simp only [idxEquiv_apply, projIn_join, projOut_join]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_comm

theorem tensorOne_mul (S : Finset κ) (A B : Matrix (IdxIn d S) (IdxIn d S) ℂ) :
    tensorOne S A * tensorOne S B = tensorOne S (A * B) := by
  ext x y
  rw [Matrix.mul_apply, ← (idxEquiv S).sum_comp, Fintype.sum_prod_type, Finset.sum_comm,
    Finset.sum_eq_single_of_mem (projOut S x) (Finset.mem_univ _)]
  · by_cases h : projOut S x = projOut S y
    · simp [idxEquiv_apply, Statements.tensorOne, projIn_join, projOut_join, h, Matrix.mul_apply]
    · simp [idxEquiv_apply, Statements.tensorOne, projIn_join, projOut_join, h]
  · intro v _ hv
    simp [idxEquiv_apply, Statements.tensorOne, projOut_join, Ne.symm hv]

def tensorOneWithin {X Y : Finset κ} (hXY : X ⊆ Y) (A : Matrix (IdxIn d X) (IdxIn d X) ℂ) :
    Matrix (IdxIn d Y) (IdxIn d Y) ℂ := fun u u' =>
  if ∀ i : {i // i ∈ Y}, i.1 ∉ X → u i = u' i then
    A (fun i => u ⟨i.1, hXY i.2⟩) (fun i => u' ⟨i.1, hXY i.2⟩)
  else 0

theorem tensorOne_tensorOneWithin {X Y : Finset κ} (hXY : X ⊆ Y)
    (A : Matrix (IdxIn d X) (IdxIn d X) ℂ) :
    tensorOne Y (tensorOneWithin hXY A) = tensorOne X A := by
  ext x y
  simp only [Statements.tensorOne, tensorOneWithin]
  by_cases hY : projOut Y x = projOut Y y
  · by_cases hm : ∀ i : {i // i ∈ Y}, i.1 ∉ X → projIn Y x i = projIn Y y i
    · have hX : projOut X x = projOut X y := by
        funext i
        by_cases hiY : i.1 ∈ Y
        · exact hm ⟨i.1, hiY⟩ i.2
        · exact congrFun hY ⟨i.1, hiY⟩
      rw [ite_eq_left hY, ite_eq_left hm, ite_eq_left hX]
      rfl
    · have hX : projOut X x ≠ projOut X y := fun hX => hm fun i hi => congrFun hX ⟨i.1, hi⟩
      rw [ite_eq_left hY, ite_eq_right hm, ite_eq_right hX]
  · have hX : projOut X x ≠ projOut X y := fun hX =>
      hY (funext fun i => congrFun hX ⟨i.1, fun h => i.2 (hXY h)⟩)
    rw [ite_eq_right hY, ite_eq_right hX]

theorem tensorOne_mul_tensorOne_apply_of_disjoint {X Y : Finset κ} (h : Disjoint X Y)
    (A : Matrix (IdxIn d X) (IdxIn d X) ℂ) (B : Matrix (IdxIn d Y) (IdxIn d Y) ℂ) (x y : Idx d) :
    (tensorOne X A * tensorOne Y B) x y =
      if ∀ i, i ∉ X → i ∉ Y → x i = y i then
        A (projIn X x) (projIn X y) * B (projIn Y x) (projIn Y y)
      else 0 := by
  set z : Idx d := fun i => if i ∈ X then y i else x i with hz
  have hXz : projOut X z = projOut X x := funext fun i => by simp [hz, projOut, i.2]
  have hXz' : projIn X z = projIn X y := funext fun i => by simp [hz, projIn, i.2]
  have hYz : projIn Y z = projIn Y x := funext fun i => by
    simp [hz, projIn, Finset.disjoint_right.1 h i.2]
  have hYz' : projOut Y z = projOut Y y ↔ ∀ i, i ∉ X → i ∉ Y → x i = y i := by
    constructor
    · intro hc i hiX hiY
      have := congrFun hc ⟨i, hiY⟩
      simpa [hz, projOut, hiX] using this
    · intro hc
      funext i
      by_cases hiX : i.1 ∈ X
      · simp [hz, projOut, hiX]
      · simp [hz, projOut, hiX, hc i.1 hiX i.2]
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem z (Finset.mem_univ _)]
  · simp only [Statements.tensorOne, hXz.symm, hXz', hYz, ite_true]
    by_cases hc : ∀ i, i ∉ X → i ∉ Y → x i = y i
    · rw [ite_eq_left (hYz'.2 hc), ite_eq_left hc]
    · rw [ite_eq_right (fun h' => hc (hYz'.1 h')), ite_eq_right hc, mul_zero]
  · intro w _ hw
    simp only [Statements.tensorOne]
    by_cases h1 : projOut X x = projOut X w
    · by_cases h2 : projOut Y w = projOut Y y
      · refine absurd (funext fun i => ?_) hw
        by_cases hiX : i ∈ X
        · have := congrFun h2 ⟨i, Finset.disjoint_left.1 h hiX⟩
          simpa [hz, projOut, hiX] using this
        · have := congrFun h1 ⟨i, hiX⟩
          simpa [hz, projOut, hiX] using this.symm
      · rw [ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul]

theorem commute_tensorOne_of_disjoint {X Y : Finset κ} (h : Disjoint X Y)
    (A : Matrix (IdxIn d X) (IdxIn d X) ℂ) (B : Matrix (IdxIn d Y) (IdxIn d Y) ℂ) :
    Commute (tensorOne X A) (tensorOne Y B) := by
  unfold Commute SemiconjBy
  ext x y
  rw [tensorOne_mul_tensorOne_apply_of_disjoint h, tensorOne_mul_tensorOne_apply_of_disjoint
    h.symm]
  have hc : (∀ i, i ∉ X → i ∉ Y → x i = y i) ↔ ∀ i, i ∉ Y → i ∉ X → x i = y i :=
    ⟨fun hc i hY hX => hc i hX hY, fun hc i hX hY => hc i hY hX⟩
  by_cases h1 : ∀ i, i ∉ X → i ∉ Y → x i = y i
  · rw [ite_eq_left h1, ite_eq_left (hc.1 h1), mul_comm]
  · rw [ite_eq_right h1, ite_eq_right fun h2 => h1 (hc.2 h2)]

end PartialTrace

section Vanishing

variable {T : Type} [Fintype T] [DecidableEq T]

theorem commute_matrixLog (A : Matrix T T ℂ) : Commute (matrixLog A) A := by
  by_cases hA : A.IsHermitian
  · have h1 := matrixFunction_mul (fun x => (Real.log x : ℂ)) (fun x => (x : ℂ)) hA
    have h2 := matrixFunction_mul (fun x => (x : ℂ)) (fun x => (Real.log x : ℂ)) hA
    rw [matrixFunction_ofReal hA] at h1 h2
    unfold Commute SemiconjBy matrixLog
    rw [h1, h2]
    congr 1
    funext x
    exact mul_comm _ _
  · unfold matrixLog
    rw [matrixFunction_of_not_isHermitian _ hA]
    exact Commute.zero_left A

omit [DecidableEq T] in
theorem trace_mul_commutator_eq_zero {L R : Matrix T T ℂ} (h : Commute L R) (C : Matrix T T ℂ) :
    (R * (L * C - C * L)).trace = 0 := by
  rw [Matrix.mul_sub, trace_sub, ← Matrix.mul_assoc, ← h.eq, trace_mul_cycle,
    trace_mul_comm R (C * L), sub_self]

end Vanishing

section Converse

variable {κ : Type} [Fintype κ] [DecidableEq κ] {d : κ → ℕ}

theorem mixedModularCommutator_eq_zero {X Y : Finset κ} (ρ : Matrix (Idx d) (Idx d) ℂ)
    (h : X \ Y = ∅ ∨ X ∩ Y = ∅ ∨ Y \ X = ∅) : mixedModularCommutator X Y ρ = 0 := by
  unfold mixedModularCommutator
  rw [trace_commutator_mul]
  set LX := matrixLog (reducedMatrix X ρ)
  set LY := matrixLog (reducedMatrix Y ρ)
  suffices hz : (ρ * (tensorOne Y LY * tensorOne X LX - tensorOne X LX * tensorOne Y LY)).trace = 0
    by rw [hz, mul_zero]
  rcases h with h | h | h
  · have hXY : X ⊆ Y := Finset.sdiff_eq_empty_iff_subset.1 h
    rw [← tensorOne_tensorOneWithin hXY LX, tensorOne_mul, tensorOne_mul, ← tensorOne_sub,
      trace_mul_tensorOne]
    exact trace_mul_commutator_eq_zero (commute_matrixLog _) _
  · have hd : Disjoint X Y := Finset.disjoint_iff_inter_eq_empty.2 h
    rw [(commute_tensorOne_of_disjoint hd LX LY).eq, sub_self, Matrix.mul_zero, trace_zero]
  · have hYX : Y ⊆ X := Finset.sdiff_eq_empty_iff_subset.1 h
    rw [← tensorOne_tensorOneWithin hYX LY, tensorOne_mul, tensorOne_mul, ← tensorOne_sub,
      trace_mul_tensorOne, ← neg_sub, Matrix.mul_neg, trace_neg,
      trace_mul_commutator_eq_zero (commute_matrixLog _), neg_zero]

theorem nonempty_of_mixedModularCommutator_ne_zero {X Y : Finset κ}
    {ρ : Matrix (Idx d) (Idx d) ℂ} (h : mixedModularCommutator X Y ρ ≠ 0) :
    (X \ Y).Nonempty ∧ (X ∩ Y).Nonempty ∧ (Y \ X).Nonempty := by
  refine ⟨Finset.nonempty_iff_ne_empty.2 fun h1 => h ?_,
    Finset.nonempty_iff_ne_empty.2 fun h2 => h ?_, Finset.nonempty_iff_ne_empty.2 fun h3 => h ?_⟩
  · exact mixedModularCommutator_eq_zero ρ (Or.inl h1)
  · exact mixedModularCommutator_eq_zero ρ (Or.inr (Or.inl h2))
  · exact mixedModularCommutator_eq_zero ρ (Or.inr (Or.inr h3))

end Converse

end

end B0110
