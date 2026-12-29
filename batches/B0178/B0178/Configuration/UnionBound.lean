module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Set.Card

@[expose] public section

noncomputable section

namespace B0178

variable {ι T : Type} [Fintype ι] [DecidableEq ι] [Fintype T]

theorem card_filter_mul_card_le (P : (ι → T) → Prop) [DecidablePred P] (i : ι) (s : ℕ)
    (h : ∀ x : ι → T, {t : T | P (Function.update x i t)}.ncard ≤ s) :
    (Finset.univ.filter P).card * Fintype.card T ≤ s * Fintype.card (ι → T) := by
  classical
  have e : (Finset.univ.filter fun q : (ι → T) × T => P (Function.update q.1 i q.2)).card =
      (Finset.univ.filter fun q : (ι → T) × T => P q.1).card := by
    refine Finset.card_bij' (fun q _ => (Function.update q.1 i q.2, q.1 i))
      (fun q _ => (Function.update q.1 i q.2, q.1 i)) ?_ ?_ ?_ ?_
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      exact hq
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      simpa using hq
    · intro q _
      simp
    · intro q _
      simp
  have h1 : (Finset.univ.filter fun q : (ι → T) × T => P q.1).card =
      (Finset.univ.filter P).card * Fintype.card T := by
    rw [← Finset.univ_product_univ, Finset.filter_product_left, Finset.card_product,
      Finset.card_univ]
  have h2 : (Finset.univ.filter fun q : (ι → T) × T => P (Function.update q.1 i q.2)).card ≤
      s * Fintype.card (ι → T) := by
    rw [Finset.card_filter,
      Fintype.sum_prod_type' (fun x t => if P (Function.update x i t) then 1 else 0)]
    calc ∑ x : ι → T, ∑ t : T, (if P (Function.update x i t) then 1 else 0)
        = ∑ x : ι → T, (Finset.univ.filter fun t : T => P (Function.update x i t)).card :=
          Finset.sum_congr rfl fun x _ => (Finset.card_filter _ _).symm
      _ ≤ ∑ _x : ι → T, s := Finset.sum_le_sum fun x _ => by
          have hx := h x
          have e : {t : T | P (Function.update x i t)} =
              ↑(Finset.univ.filter fun t : T => P (Function.update x i t)) := by
            ext
            simp
          rw [e, Set.ncard_coe_finset] at hx
          exact hx
      _ = s * Fintype.card (ι → T) := by simp [mul_comm]
  rw [← h1, ← e]
  exact h2

theorem exists_forall_not_of_sum_lt {J : Type} (bad : J → (ι → T) → Prop) (s : J → ℕ)
    (Js : Finset J)
    (h : ∀ j ∈ Js, ∃ i : ι, ∀ x : ι → T, {t : T | bad j (Function.update x i t)}.ncard ≤ s j)
    (hsum : ∑ j ∈ Js, s j < Fintype.card T) : ∃ x : ι → T, ∀ j ∈ Js, ¬ bad j x := by
  classical
  by_contra hcon
  push Not at hcon
  have hT : 0 < Fintype.card T := lt_of_le_of_lt (Nat.zero_le _) hsum
  have hcover : (Finset.univ : Finset (ι → T)) ⊆
      Js.biUnion fun j => Finset.univ.filter (bad j) := by
    intro x _
    obtain ⟨j, hj, hb⟩ := hcon x
    exact Finset.mem_biUnion.2 ⟨j, hj, by simpa using hb⟩
  have hcard := (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  rw [Finset.card_univ] at hcard
  have hbound : ∀ j ∈ Js, (Finset.univ.filter (bad j)).card * Fintype.card T ≤
      s j * Fintype.card (ι → T) := by
    intro j hj
    obtain ⟨i, hi⟩ := h j hj
    exact card_filter_mul_card_le (bad j) i (s j) hi
  have h3 : Fintype.card (ι → T) * Fintype.card T ≤
      (∑ j ∈ Js, s j) * Fintype.card (ι → T) := by
    calc Fintype.card (ι → T) * Fintype.card T
        ≤ (∑ j ∈ Js, (Finset.univ.filter (bad j)).card) * Fintype.card T :=
          Nat.mul_le_mul_right _ hcard
      _ = ∑ j ∈ Js, (Finset.univ.filter (bad j)).card * Fintype.card T := Finset.sum_mul _ _ _
      _ ≤ ∑ j ∈ Js, s j * Fintype.card (ι → T) := Finset.sum_le_sum hbound
      _ = (∑ j ∈ Js, s j) * Fintype.card (ι → T) := (Finset.sum_mul _ _ _).symm
  have hpos : 0 < Fintype.card (ι → T) := by
    rw [Fintype.card_fun]
    exact pow_pos hT _
  have h5 := lt_of_le_of_lt h3 (Nat.mul_lt_mul_of_pos_right hsum hpos)
  rw [mul_comm] at h5
  exact lt_irrefl _ h5

end B0178
