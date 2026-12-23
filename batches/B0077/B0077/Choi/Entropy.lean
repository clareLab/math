module

public import B0077.Choi.Basic

@[expose] public section

namespace B0077

open Matrix Finset
open scoped symmDiff

variable {n q : ℕ}

theorem card_symmDiff_eq_add (J J' : Finset (Fin n)) :
    (J ∆ J').card = (J \ J').card + (J' \ J).card := by
  have c1 := card_sdiff_add_card_inter J' J
  have c2 := card_sdiff_add_card_inter J J'
  have c3 := card_symmDiff_add_two_mul J J'
  rw [inter_comm J' J] at c1
  omega

noncomputable def choiEntropy (U : Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ)
    (I J : Finset (Fin n)) : ℝ :=
  vonNeumannEntropy (reducedState (D := fun _ => q) (choiVector U) (I.disjSum J)) /
    Real.logb 2 q

section Unitary

variable (hq : 2 ≤ q) {U : Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ}
  (hU : U ∈ Matrix.unitaryGroup (Fin n → Fin q) ℂ)

include hq in
theorem logb_two_pos : 0 < Real.logb 2 (q : ℝ) :=
  Real.logb_pos one_lt_two (by exact_mod_cast (by omega : 1 < q))

include hq hU in
theorem choiEntropy_nonneg (I J : Finset (Fin n)) : 0 ≤ choiEntropy U I J :=
  div_nonneg (vonNeumannEntropy_reducedState_nonneg _ (choiVector_norm (by omega) hU) _)
    (logb_two_pos hq).le

include hq hU in
theorem choiEntropy_empty : choiEntropy U ∅ ∅ = 0 := by
  rw [choiEntropy, empty_disjSum_empty,
    vonNeumannEntropy_reducedState_empty _ (choiVector_norm (by omega) hU), zero_div]

include hq in
theorem choiEntropy_inter_add_union (I I' J J' : Finset (Fin n)) :
    choiEntropy U (I ∩ I') (J ∩ J') + choiEntropy U (I ∪ I') (J ∪ J') ≤
      choiEntropy U I J + choiEntropy U I' J' := by
  have h := vonNeumannEntropy_union_add_inter_le (D := fun _ : Fin n ⊕ Fin n => q)
    (fun _ => by omega) (choiVector U) (I.disjSum J) (I'.disjSum J')
  rw [← disjSum_union, ← disjSum_inter] at h
  simp only [choiEntropy, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith) (logb_two_pos hq).le

include hq hU in
theorem vonNeumannEntropy_choiVector_singleton_le (a : Fin n ⊕ Fin n) :
    vonNeumannEntropy (reducedState (D := fun _ => q) (choiVector U) {a}) ≤ Real.logb 2 q := by
  have h := vonNeumannEntropy_reducedState_le_card (q := q) (choiVector U)
    (choiVector_norm (by omega) hU) {a}
  rwa [card_singleton, Nat.cast_one, one_mul] at h

include hq hU in
theorem abs_card_sub_le_choiEntropy (I J : Finset (Fin n)) :
    |(I.card : ℝ) - J.card| ≤ choiEntropy U I J := by
  have hL := logb_two_pos hq
  have hD : ∀ _ : Fin n ⊕ Fin n, 0 < q := fun _ => by omega
  have hψ := choiVector_norm (by omega) hU
  have h1 := vonNeumannEntropy_le_union_add (D := fun _ : Fin n ⊕ Fin n => q) hD (choiVector U)
    hψ (disjoint_disjSum_empty I J)
  have h2 := vonNeumannEntropy_le_union_add (D := fun _ : Fin n ⊕ Fin n => q) hD (choiVector U)
    hψ (disjoint_disjSum_empty I J).symm
  rw [disjSum_empty_union] at h1
  rw [union_comm, disjSum_empty_union] at h2
  rw [vonNeumannEntropy_choiVector_inputs (by omega) hU,
    vonNeumannEntropy_choiVector_outputs (by omega) hU] at h1 h2
  have e : ((I.card : ℝ) - J.card) * Real.logb 2 q =
      I.card * Real.logb 2 q - J.card * Real.logb 2 q := by ring
  have key : |(I.card : ℝ) - J.card| * Real.logb 2 q ≤
      vonNeumannEntropy (reducedState (D := fun _ => q) (choiVector U) (I.disjSum J)) := by
    rw [← abs_of_pos hL, ← abs_mul, abs_le, e]
    constructor <;> linarith
  rw [choiEntropy]
  exact (le_div_iff₀ hL).mpr key

include hq hU in
theorem abs_choiEntropy_insert_sub_le (I J : Finset (Fin n)) (j : Fin n) (hj : j ∉ J) :
    |choiEntropy U I (insert j J) - choiEntropy U I J| ≤ 1 := by
  have hL := logb_two_pos hq
  have hD : ∀ _ : Fin n ⊕ Fin n, 0 < q := fun _ => by omega
  have hψ := choiVector_norm (by omega) hU
  have ha : Disjoint (I.disjSum J) {Sum.inr j} := by
    rw [disjoint_singleton_right]
    simpa using hj
  have h1 := vonNeumannEntropy_union_le (D := fun _ : Fin n ⊕ Fin n => q) hD (choiVector U) hψ
    (I.disjSum J) {Sum.inr j}
  have h2 := vonNeumannEntropy_le_union_add (D := fun _ : Fin n ⊕ Fin n => q) hD (choiVector U)
    hψ ha
  have h3 := vonNeumannEntropy_choiVector_singleton_le hq hU (Sum.inr j)
  rw [choiEntropy, choiEntropy, insert_inr_disjSum, ← sub_div, abs_div, abs_of_pos hL,
    div_le_one hL, abs_le]
  constructor <;> linarith

include hq hU in
theorem choiEntropy_le_add_card (I J J' : Finset (Fin n)) :
    choiEntropy U I J' ≤ choiEntropy U I J + (J ∆ J').card :=
  le_add_card_symmDiff (fun J => choiEntropy U I J)
    (fun J j hj => abs_choiEntropy_insert_sub_le hq hU I J j hj) J J'

include hq hU in
theorem card_symmDiff_le_choiEntropy_add (I J J' : Finset (Fin n)) :
    ((J ∆ J').card : ℝ) ≤ choiEntropy U I J + choiEntropy U I J' := by
  have hL := logb_two_pos hq
  have h := vonNeumannEntropy_sdiff_add_sdiff_le (D := fun _ : Fin n ⊕ Fin n => q)
    (fun _ => by omega) (choiVector U) (I.disjSum J) (I.disjSum J')
  rw [disjSum_sdiff, disjSum_sdiff, sdiff_self, bot_eq_empty,
    vonNeumannEntropy_choiVector_outputs (by omega) hU,
    vonNeumannEntropy_choiVector_outputs (by omega) hU] at h
  rw [card_symmDiff_eq_add, choiEntropy, choiEntropy, ← add_div, le_div_iff₀ hL]
  push_cast
  linarith

include hq hU in
theorem card_symmDiff_le_choiEntropy_add_card_add (I I' J J' : Finset (Fin n)) :
    ((I ∆ I').card : ℝ) ≤ choiEntropy U I J + (J ∆ J').card + choiEntropy U I' J' := by
  have hL := logb_two_pos hq
  have h := vonNeumannEntropy_sdiff_add_sdiff_le (D := fun _ : Fin n ⊕ Fin n => q)
    (fun _ => by omega) (choiVector U) (I.disjSum J) (I'.disjSum J)
  rw [disjSum_sdiff, disjSum_sdiff, sdiff_self, bot_eq_empty,
    vonNeumannEntropy_choiVector_inputs (by omega) hU,
    vonNeumannEntropy_choiVector_inputs (by omega) hU] at h
  have h1 : ((I ∆ I').card : ℝ) ≤ choiEntropy U I J + choiEntropy U I' J := by
    rw [card_symmDiff_eq_add, choiEntropy, choiEntropy, ← add_div, le_div_iff₀ hL]
    push_cast
    linarith
  have h2 := choiEntropy_le_add_card hq hU I' J' J
  rw [symmDiff_comm] at h2
  linarith

noncomputable def choiEntropyFunction : EntropyFunction n where
  entropy := choiEntropy U
  entropy_nonneg := choiEntropy_nonneg hq hU
  entropy_empty := choiEntropy_empty hq hU
  entropy_inter_add_entropy_union := choiEntropy_inter_add_union hq
  abs_card_sub_le_entropy := abs_card_sub_le_choiEntropy hq hU
  entropy_le_entropy_add_card := choiEntropy_le_add_card hq hU
  card_le_entropy_add_entropy := card_symmDiff_le_choiEntropy_add hq hU
  card_le_entropy_add_card_add_entropy := card_symmDiff_le_choiEntropy_add_card_add hq hU

theorem iInf_vonNeumannEntropy_choiVector_eq (I : Finset (Fin n)) :
    ⨅ J : Finset (Fin n), vonNeumannEntropy (reducedState (D := fun _ => q) (choiVector U)
      (I.disjSum J)) = Real.logb 2 q * (choiEntropyFunction hq hU).minimum I := by
  have hL := logb_two_pos hq
  have hbdd : BddBelow (Set.range fun J : Finset (Fin n) =>
      vonNeumannEntropy (reducedState (D := fun _ => q) (choiVector U) (I.disjSum J))) :=
    (Set.finite_range _).bddBelow
  have he : Real.logb 2 q * (choiEntropyFunction hq hU).minimum I =
      vonNeumannEntropy (reducedState (D := fun _ => q) (choiVector U)
        (I.disjSum ((choiEntropyFunction hq hU).minimizer I))) := by
    change Real.logb 2 q * choiEntropy U I ((choiEntropyFunction hq hU).minimizer I) = _
    rw [choiEntropy]
    field_simp
  rw [he]
  refine le_antisymm (ciInf_le hbdd _) (le_ciInf fun J => ?_)
  have h : choiEntropy U I ((choiEntropyFunction hq hU).minimizer I) ≤ choiEntropy U I J :=
    (choiEntropyFunction hq hU).entropy_minimizer_le I J
  rw [choiEntropy, choiEntropy] at h
  exact (div_le_div_iff_of_pos_right hL).mp h

include hq hU in
theorem exists_perm_vonNeumannEntropy_choiVector_le : ∃ σ : Equiv.Perm (Fin n),
    ∀ K : Finset (Fin n), vonNeumannEntropy (reducedState (D := fun _ => q) (choiVector U)
      (K.disjSum (K.map σ.toEmbedding))) ≤
        312 * ((∑ I : Finset (Fin n), ⨅ J : Finset (Fin n),
          vonNeumannEntropy (reducedState (D := fun _ => q) (choiVector U) (I.disjSum J))) /
            2 ^ n) := by
  have hL := logb_two_pos hq
  obtain ⟨σ, hσ⟩ := (choiEntropyFunction hq hU).exists_perm_entropy_le
  refine ⟨σ, fun K => ?_⟩
  have h : choiEntropy U K (K.map σ.toEmbedding) ≤
      312 * ((∑ I, (choiEntropyFunction hq hU).minimum I) / 2 ^ n) := hσ K
  simp only [iInf_vonNeumannEntropy_choiVector_eq hq hU, ← Finset.mul_sum]
  rw [choiEntropy, div_le_iff₀ hL] at h
  have e : 312 * ((Real.logb 2 q * ∑ I, (choiEntropyFunction hq hU).minimum I) / 2 ^ n) =
      312 * ((∑ I, (choiEntropyFunction hq hU).minimum I) / 2 ^ n) * Real.logb 2 q := by ring
  rw [e]
  exact h

end Unitary

end B0077
