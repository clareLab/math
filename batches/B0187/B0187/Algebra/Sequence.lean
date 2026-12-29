module

public import Mathlib.Data.Nat.Basic
public import Mathlib.Order.Basic
public import Mathlib.Tactic.Choose
public import Mathlib.Logic.Function.Basic
public import Mathlib.Tactic.Basic

@[expose] public section

namespace B0187

noncomputable section

variable {A : Type*} [Zero A]

theorem exists_sequence_of_prefix (s : ℕ → A) (P : ℕ → (ℕ → A) → Prop)
    (h : ∀ i m (b : ℕ → A), ∃ q ≥ m, (∀ j ≥ m, b j = 0) →
      ∀ a : ℕ → A, (∀ j < q, a j = b j) → P i a) :
    ∃ a : ℕ → A, (∀ j < 2, a j = 0) ∧ (∀ i, ∃ j, a j = s i) ∧ ∀ i, P i a := by
  classical
  choose q hq hp using h
  let step (i : ℕ) (p : ℕ × (ℕ → A)) : ℕ × (ℕ → A) :=
    (q i p.1 p.2 + 1, Function.update p.2 (q i p.1 p.2) (s i))
  let f : ℕ → ℕ × (ℕ → A) := Nat.rec (2, fun _ => 0) step
  let m := fun i => (f i).1
  let b := fun i => (f i).2
  have hm : ∀ i, m (i + 1) = q i (m i) (b i) + 1 := fun i => rfl
  have hb : ∀ i, b (i + 1) = Function.update (b i) (q i (m i) (b i)) (s i) :=
    fun i => rfl
  have hinc (i : ℕ) : m i < m (i + 1) := by
    rw [hm]
    exact Nat.lt_succ_of_le (hq _ _ _)
  have hle (i : ℕ) : i ≤ m i := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih => exact Nat.succ_le_of_lt (ih.trans_lt (hinc i))
  have hmono (i l : ℕ) (hl : i ≤ l) : m i ≤ m l := by
    induction l, hl using Nat.le_induction with
    | base => exact le_rfl
    | succ l _ ih => exact ih.trans (hinc l).le
  have hs (i j : ℕ) (hj : j < m i) (l : ℕ) (hl : i ≤ l) : b l j = b i j := by
    induction l, hl using Nat.le_induction with
    | base => rfl
    | succ l hl ih =>
      have hml := hmono i l hl
      rw [hb, Function.update_of_ne (hj.trans_le (hml.trans (hq _ _ _))).ne, ih]
  have hz (i : ℕ) : ∀ j ≥ m i, b i j = 0 := by
    induction i with
    | zero => exact fun _ _ => rfl
    | succ i ih =>
      intro j hj
      rw [hm] at hj
      rw [hb, Function.update_of_ne (Nat.ne_of_gt hj)]
      exact ih j ((hq i (m i) (b i)).trans (Nat.le_of_lt hj))
  let a := fun j => b (j + 1) j
  have ha (i j : ℕ) (hj : j < m i) : a j = b i j := by
    have hj' : j < m (j + 1) := Nat.lt_of_succ_le (hle _)
    exact (hs (j + 1) j hj' (i + j + 1) (by omega)).symm.trans
      (hs i j hj (i + j + 1) (by omega))
  refine ⟨a, fun j hj => ha 0 j hj, fun i => ⟨q i (m i) (b i), ?_⟩,
    fun i => hp i (m i) (b i) (hz i) a fun j hj => ?_⟩
  · rw [ha (i + 1) _ (by rw [hm]; exact Nat.lt_succ_self _), hb, Function.update_self]
  · rw [ha (i + 1) _ (by rw [hm]; exact Nat.lt_succ_of_lt hj), hb, Function.update_of_ne hj.ne]

end

end B0187
