module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith

@[expose] public section

namespace B0029
open Finset


def pre (A : Finset ℕ) (x : ℕ) := (A.filter (· < x)).card
def scaledCount (c a i : ℕ) := i + c * i / a
def slack (n q : ℕ) (A : Finset ℕ) (x : ℕ) := n + x - scaledCount (n - q) A.card (pre A x)
def extension (n q : ℕ) (A : Finset ℕ) : Finset ℕ :=
  (range n).filter fun x => x ∉ A ∧
    (∀ y ≤ x, slack n q A y ≤ slack n q A x) ∧
    ∀ y ≤ n, slack n q A y ≤ slack n q A x + (q - A.card)
def upperEnd (n q : ℕ) (A : Finset ℕ) := A ∪ extension n q A

variable {A : Finset ℕ} {n q x y : ℕ}

theorem pre_le (A : Finset ℕ) (x : ℕ) : pre A x ≤ A.card := card_le_card (filter_subset ..)

theorem pre_step (A : Finset ℕ) (x : ℕ) :
    pre A (x + 1) = pre A x + if x ∈ A then 1 else 0 := by
  by_cases h : x ∈ A
  · have eq : A.filter (· < x + 1) = insert x (A.filter (· < x)) := by
      ext i
      simp only [mem_filter, mem_insert]
      by_cases e : i = x
      · simp [e, h]
      simp only [e, false_or, show i < x + 1 ↔ i < x by omega]
    rw [pre, eq, card_insert_of_notMem (by simp), ite_eq_left h]
    rfl
  have eq : A.filter (· < x + 1) = A.filter (· < x) := by
    ext i
    simp only [mem_filter]
    by_cases e : i = x
    · simp [e, h]
    rw [show i < x + 1 ↔ i < x by omega]
  simp [pre, eq, h]

theorem scaledCount_mono (c a : ℕ) (h : x ≤ y) : scaledCount c a x ≤ scaledCount c a y :=
  Nat.add_le_add h (Nat.div_le_div_right (Nat.mul_le_mul_left _ h))

theorem scaledCount_le (A : Finset ℕ) (x c : ℕ) : scaledCount c A.card (pre A x) ≤ A.card + c := by
  have low := scaledCount_mono c A.card (pre_le A x)
  by_cases e : A.card = 0
  · exact low.trans (by simp [e, scaledCount])
  simpa only [scaledCount, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero e)] using low

theorem slack_add_scaledCount (hle : A.card ≤ q) (size : q ≤ n) (x : ℕ) :
    slack n q A x + scaledCount (n - q) A.card (pre A x) = n + x := by
  have := scaledCount_le A x (n - q)
  unfold slack
  omega

theorem slack_end (sub : A ⊆ range n) (pos : 0 < A.card) (hle : A.card ≤ q)
    (size : q ≤ n) : slack n q A n = n + (q - A.card) := by
  have eq : pre A n = A.card := congrArg Finset.card (filter_true_of_mem
    (fun _ h => mem_range.mp (sub h)))
  have h := slack_add_scaledCount hle size n
  rw [eq, scaledCount, Nat.mul_div_cancel _ pos] at h
  omega

theorem slack_succ_le (hle : A.card ≤ q) (size : q ≤ n) (x : ℕ) :
    slack n q A (x + 1) ≤ slack n q A x + if x ∈ A then 0 else 1 := by
  have a := slack_add_scaledCount hle size x
  have b := slack_add_scaledCount hle size (x + 1)
  rw [pre_step] at b
  by_cases h : x ∈ A
  · have inc := Nat.div_le_div_right (c := A.card)
      (Nat.mul_le_mul_left (n - q) (show pre A x ≤ pre A x + 1 by omega))
    simp only [scaledCount, ite_eq_left h] at a b ⊢
    omega
  simp only [ite_eq_right h, Nat.add_zero] at b ⊢
  omega

theorem le_card_upperEnd (sub : A ⊆ range n) (pos : 0 < A.card) (hle : A.card ≤ q)
    (size : q ≤ n) : q ≤ (upperEnd n q A).card := by
  let f := slack n q A
  let peak := (range (n + 1)).sup f
  have top (x : ℕ) (h : x ≤ n) : f x ≤ peak := le_sup (f := f) (mem_range.mpr (by omega))
  have large : n + (q - A.card) ≤ peak :=
    (slack_end sub pos hle size).symm.le.trans (top n le_rfl)
  have get (t : Fin (q - A.card)) :
      ∃ x ∈ extension n q A, f x = peak - (q - A.card) + t.val := by
    let level := peak - (q - A.card) + t.val
    have peak_high : level < peak := by unfold level; omega
    have reaches : ∃ y, y ≤ n ∧ level < f y := by
      by_contra! h
      exact peak_high.not_ge (Finset.sup_le fun y hy => h y (by have := mem_range.mp hy; omega))
    obtain ⟨le, up⟩ := Nat.find_spec reaches
    obtain ⟨x, eq⟩ : ∃ x, Nat.find reaches = x + 1 := by
      apply Nat.exists_eq_succ_of_ne_zero
      intro zero
      rw [zero] at up
      have start : f 0 ≤ n := Nat.sub_le _ _
      unfold level at up
      omega
    rw [eq] at up le
    have early (i : ℕ) (h : i ≤ x) : f i ≤ level := by
      by_contra! later
      have := Nat.find_min' reaches (m := i) ⟨by omega, later⟩
      omega
    have a := early x le_rfl
    have step : f (x + 1) ≤ f x + if x ∈ A then 0 else 1 := slack_succ_le hle size x
    have hit : f x = level := by split at step <;> omega
    refine ⟨x, mem_filter.mpr ⟨mem_range.mpr le, ?_, fun i h => (early i h).trans_eq hit.symm,
      fun i h => (top i h).trans ?_⟩, hit⟩
    · intro yes
      rw [ite_eq_left yes] at step
      omega
    · change peak ≤ f x + _
      unfold level at hit
      omega
  choose pick mem target using get
  have inj : Function.Injective pick := by
    intro i j eq
    exact Fin.ext (Nat.add_left_cancel ((target i).symm.trans
      ((congrArg f eq).trans (target j))))
  have many := card_le_card_of_injOn pick (s := univ) (fun i _ => mem i) inj.injOn
  rw [card_univ, Fintype.card_fin] at many
  have separate : Disjoint A (extension n q A) :=
    disjoint_left.mpr fun _ h left => (mem_filter.mp left).2.1 h
  rw [upperEnd, card_union_of_disjoint separate]
  omega

end B0029
