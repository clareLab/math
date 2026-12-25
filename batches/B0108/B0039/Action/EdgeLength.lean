module

public import B0039.Statements.Main
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

namespace B0039

open Topology Filter Set Real

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {ι : Type*}

def nbrs (I : Finset ι) (τ : ι → Equiv.Perm V) (x y : V) : Finset ι :=
  I.filter fun i => y = τ i x ∨ x = τ i y

def edgeLength (I : Finset ι) (τ : ι → Equiv.Perm V) (c : ι → ℝ) (x y : V) : ℝ :=
  if x = y then 0 else
    if h : (nbrs I τ x y).Nonempty then (nbrs I τ x y).inf' h c else logb 2 (2 * Fintype.card V)

omit [Fintype V] [Nonempty V] in
theorem nbrs_symm (I : Finset ι) (τ : ι → Equiv.Perm V) (x y : V) :
    nbrs I τ x y = nbrs I τ y x := by
  unfold nbrs
  exact Finset.filter_congr fun i _ => or_comm

omit [Nonempty V] in
theorem edgeLength_symm (I : Finset ι) (τ : ι → Equiv.Perm V) (c : ι → ℝ) (x y : V) :
    edgeLength I τ c x y = edgeLength I τ c y x := by
  unfold edgeLength
  by_cases h : x = y
  · subst h
    rfl
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
    simp only [nbrs_symm I τ x y]

omit [Nonempty V] in
theorem edgeLength_diag (I : Finset ι) (τ : ι → Equiv.Perm V) (c : ι → ℝ) (x : V) :
    edgeLength I τ c x x = 0 := by
  simp [edgeLength]

omit [DecidableEq V] in
theorem one_le_logb_two_card : 1 ≤ logb 2 (2 * Fintype.card V) := by
  have hc : (1 : ℝ) ≤ Fintype.card V := Nat.one_le_cast.2 Fintype.card_pos
  rw [Real.logb_mul (by norm_num) (ne_of_gt (by linarith)), Real.logb_self_eq_one (by norm_num)]
  have := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hc
  linarith

theorem one_le_edgeLength (I : Finset ι) (τ : ι → Equiv.Perm V) {c : ι → ℝ} (hc : ∀ i, 1 ≤ c i)
    {x y : V} (hxy : x ≠ y) : 1 ≤ edgeLength I τ c x y := by
  unfold edgeLength
  rw [ite_eq_right hxy]
  split_ifs with h
  · exact Finset.le_inf' h c fun i _ => hc i
  · exact one_le_logb_two_card

omit [Nonempty V] in
theorem edgeLength_le (I : Finset ι) (τ : ι → Equiv.Perm V) (c : ι → ℝ) {i : ι} (hi : i ∈ I)
    {x : V} (hx : x ≠ τ i x) : edgeLength I τ c x (τ i x) ≤ c i := by
  unfold edgeLength
  rw [ite_eq_right hx]
  have hmem : i ∈ nbrs I τ x (τ i x) := Finset.mem_filter.2 ⟨hi, Or.inl rfl⟩
  rw [dite_eq_left ⟨i, hmem⟩]
  exact Finset.inf'_le c hmem

omit [Nonempty V] in
theorem card_nbrs_le (τ : Equiv.Perm V) (x : V) :
    (Finset.univ.filter fun y => y = τ x ∨ x = τ y).card ≤ 2 := by
  have hsub : (Finset.univ.filter fun y => y = τ x ∨ x = τ y) ⊆ {τ x, τ.symm x} := by
    intro y hy
    rcases (Finset.mem_filter.1 hy).2 with h | h
    · exact Finset.mem_insert.2 (Or.inl h)
    · refine Finset.mem_insert.2 (Or.inr (Finset.mem_singleton.2 ?_))
      rw [h, Equiv.symm_apply_apply]
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

omit [DecidableEq V] in
theorem rpow_neg_logb_two_card :
    (2 : ℝ) ^ (-logb 2 (2 * Fintype.card V)) = 1 / (2 * Fintype.card V) := by
  have hc : (0 : ℝ) < 2 * Fintype.card V := by
    have : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
    positivity
  rw [Real.rpow_neg two_pos.le, Real.rpow_logb two_pos (by norm_num) hc, one_div]

theorem two_rpow_neg_edgeLength_le (I : Finset ι) (τ : ι → Equiv.Perm V) (c : ι → ℝ) {x y : V}
    (hxy : x ≠ y) :
    (2 : ℝ) ^ (-edgeLength I τ c x y) ≤
      ∑ i ∈ nbrs I τ x y, (2 : ℝ) ^ (-c i) + 1 / (2 * Fintype.card V) := by
  have hpos : (0 : ℝ) ≤ 1 / (2 * Fintype.card V) := by positivity
  unfold edgeLength
  rw [ite_eq_right hxy]
  split_ifs with h
  · obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_inf' h c
    rw [he]
    have := Finset.single_le_sum (f := fun j => (2 : ℝ) ^ (-c j))
      (fun j _ => (Real.rpow_pos_of_pos two_pos _).le) hi
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.1 h, Finset.sum_empty, zero_add]
    exact rpow_neg_logb_two_card.le

theorem kraft_edgeLength (I : Finset ι) (τ : ι → Equiv.Perm V) (c : ι → ℝ)
    (hsum : ∑ i ∈ I, (2 : ℝ) ^ (1 - c i) ≤ 1 / 2) (x : V) :
    ∑ y ∈ Finset.univ.erase x, (2 : ℝ) ^ (-edgeLength I τ c x y) ≤ 1 := by
  have hcard : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
  have h1 : ∑ y ∈ Finset.univ.erase x, (2 : ℝ) ^ (-edgeLength I τ c x y) ≤
      ∑ y ∈ Finset.univ.erase x,
        (∑ i ∈ nbrs I τ x y, (2 : ℝ) ^ (-c i) + 1 / (2 * Fintype.card V)) :=
    Finset.sum_le_sum fun y hy =>
      two_rpow_neg_edgeLength_le I τ c (Ne.symm (Finset.ne_of_mem_erase hy))
  have h2 : ∑ y ∈ Finset.univ.erase x, (1 : ℝ) / (2 * Fintype.card V) ≤ 1 / 2 := by
    calc ∑ y ∈ Finset.univ.erase x, (1 : ℝ) / (2 * Fintype.card V)
        ≤ ∑ y : V, (1 : ℝ) / (2 * Fintype.card V) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            fun _ _ _ => by positivity
      _ = 1 / 2 := by
          have := hcard.ne'
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          field_simp
  have h3 : ∑ y ∈ Finset.univ.erase x, ∑ i ∈ nbrs I τ x y, (2 : ℝ) ^ (-c i) ≤
      ∑ i ∈ I, (2 : ℝ) ^ (1 - c i) := by
    calc ∑ y ∈ Finset.univ.erase x, ∑ i ∈ nbrs I τ x y, (2 : ℝ) ^ (-c i)
        ≤ ∑ y : V, ∑ i ∈ nbrs I τ x y, (2 : ℝ) ^ (-c i) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            fun _ _ _ => Finset.sum_nonneg fun _ _ => (Real.rpow_pos_of_pos two_pos _).le
      _ = ∑ i ∈ I, ∑ y : V,
            if y = τ i x ∨ x = τ i y then (2 : ℝ) ^ (-c i) else 0 := by
          simp only [nbrs, Finset.sum_filter]
          exact Finset.sum_comm
      _ ≤ ∑ i ∈ I, (2 : ℝ) ^ (1 - c i) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          have hc2 := card_nbrs_le (τ i) x
          have e : (2 : ℝ) ^ (1 - c i) = 2 * (2 : ℝ) ^ (-c i) := by
            rw [sub_eq_add_neg, Real.rpow_add two_pos, Real.rpow_one]
          rw [e]
          have hp : (0 : ℝ) < (2 : ℝ) ^ (-c i) := Real.rpow_pos_of_pos two_pos _
          have hc2' : ((Finset.univ.filter fun y => y = τ i x ∨ x = τ i y).card : ℝ) ≤ 2 := by
            exact_mod_cast hc2
          nlinarith
  rw [Finset.sum_add_distrib] at h1
  linarith

end

end B0039
