module

public import B0113.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace B0113

open Finset

variable {q : ℕ}

def rowSet (S : Finset (Tri q)) (i : ℕ) : Finset ℕ :=
  (S.filter fun s => s.1.val = i).image fun s => s.2.val

def badSet (S : Finset (Tri q)) : ℕ → ℕ → Finset ℕ
  | 0, i => rowSet S i
  | n + 1, i => if badSet S n (i + 1) = ∅ then ∅ else
      rowSet S i ∪ (badSet S n (i + 1)).filter fun j => j + 1 ∈ badSet S n (i + 1)

theorem card_filter_succ_lt {B : Finset ℕ} (hB : B.Nonempty) :
    (B.filter fun j => j + 1 ∈ B).card < B.card := by
  apply card_lt_card
  rw [filter_ssubset]
  refine ⟨B.max' hB, B.max'_mem hB, fun h => ?_⟩
  have := B.le_max' _ h
  omega

theorem card_filter_ge_split (S : Finset (Tri q)) (i : ℕ) :
    (S.filter fun s => i ≤ s.1.val).card =
      (S.filter fun s => s.1.val = i).card + (S.filter fun s => i + 1 ≤ s.1.val).card := by
  rw [← card_union_of_disjoint]
  · congr 1
    ext s
    by_cases hs : s ∈ S
    · simp only [mem_filter, mem_union, hs, true_and]
      omega
    · simp [hs]
  · rw [disjoint_left]
    intro s hs hs'
    simp only [mem_filter] at hs hs'
    have := hs.2
    have := hs'.2
    omega

theorem badSet_card (S : Finset (Tri q)) (n : ℕ) : ∀ i, (badSet S n i).Nonempty →
    (badSet S n i).card + n ≤ (S.filter fun s => i ≤ s.1.val).card := by
  induction n with
  | zero =>
    intro i _
    simp only [badSet, rowSet, add_zero]
    refine card_image_le.trans (card_le_card fun s hs => ?_)
    simp only [mem_filter] at hs ⊢
    exact ⟨hs.1, by omega⟩
  | succ n ih =>
    intro i hne
    have hB : badSet S n (i + 1) ≠ ∅ := by
      intro h
      simp [badSet, h] at hne
    have hBn : (badSet S n (i + 1)).Nonempty := nonempty_iff_ne_empty.mpr hB
    have h1 := ih (i + 1) hBn
    have h2 := card_filter_succ_lt hBn
    have h3 := card_filter_ge_split S i
    have h4 : (rowSet S i).card ≤ (S.filter fun s => s.1.val = i).card := card_image_le
    simp only [badSet, hB, ↓reduceIte]
    have h5 := card_union_le (rowSet S i)
      ((badSet S n (i + 1)).filter fun j => j + 1 ∈ badSet S n (i + 1))
    omega

def triangleAdversaryWord (S : Finset (Tri q)) (b : Bool) : Word (Tri q) := fun s =>
  if s.1.val + 1 < q then decide (s.2.val ∈ badSet S (q - s.1.val - 2) (s.1.val + 1)) else b

theorem triangleTreeFrom_cost (n : ℕ) : ∀ (i : Fin q) (j : Fin (i.val + 1)), i.val + n + 1 = q →
    ∀ x, (triangleTreeFrom q n i j).cost x = n + 1 := by
  induction n with
  | zero =>
    intro i j _ x
    simp [triangleTreeFrom, DTree.cost]
  | succ n ih =>
    intro i j hi x
    have hlt : i.val + 1 < q := by omega
    simp only [triangleTreeFrom, DTree.cost, hlt, ↓reduceDIte]
    rw [ih]
    show i.val + 1 + n + 1 = q
    omega

theorem triangleTreeFrom_safe (S : Finset (Tri q)) (b : Bool) (x : Word (Tri q))
    (hx : ∀ s ∉ S, x s = triangleAdversaryWord S b s) (n : ℕ) : ∀ (i : Fin q) (j : Fin (i.val + 1)),
      i.val + n + 1 = q → j.val ∉ badSet S n i.val → (triangleTreeFrom q n i j).eval x = b := by
  induction n with
  | zero =>
    intro i j hi hj
    have hS : (⟨i, j⟩ : Tri q) ∉ S := fun h => hj (by
      simp only [badSet, rowSet]
      exact mem_image.mpr ⟨⟨i, j⟩, mem_filter.mpr ⟨h, rfl⟩, rfl⟩)
    simp only [triangleTreeFrom, DTree.eval]
    rw [hx _ hS]
    simp only [triangleAdversaryWord, show ¬ (i.val + 1 < q) by omega, ↓reduceIte]
  | succ n ih =>
    intro i j hi hj
    have hlt : i.val + 1 < q := by omega
    simp only [triangleTreeFrom, DTree.eval, hlt, ↓reduceDIte]
    refine ih _ _ ?_ ?_
    · show i.val + 1 + n + 1 = q
      omega
    show j.val + (x ⟨i, j⟩).toNat ∉ badSet S n (i.val + 1)
    by_cases hB : badSet S n (i.val + 1) = ∅
    · rw [hB]
      exact notMem_empty _
    simp only [badSet, hB, ↓reduceIte, mem_union, not_or] at hj
    obtain ⟨hjS, hjd⟩ := hj
    have hS : (⟨i, j⟩ : Tri q) ∉ S := fun h =>
      hjS (by
        simp only [rowSet]
        exact mem_image.mpr ⟨⟨i, j⟩, mem_filter.mpr ⟨h, rfl⟩, rfl⟩)
    have hn : q - i.val - 2 = n := by omega
    rw [hx _ hS]
    simp only [triangleAdversaryWord, hlt, ↓reduceIte, hn]
    by_cases hjB : j.val ∈ badSet S n (i.val + 1)
    · simp only [hjB, decide_true, Bool.toNat_true]
      intro h'
      exact hjd (mem_filter.mpr ⟨hjB, h'⟩)
    · simp [hjB]

theorem two_mul_sum_range_succ (q : ℕ) : 2 * ∑ i ∈ range q, (i + 1) = q * (q + 1) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [sum_range_succ, mul_add, ih]
    ring

theorem triangleTree_spec (hq : 1 ≤ q) : (∀ x, (triangleTree q).cost x = q) ∧
    Robust (triangleTree q).eval (q - 1) 0 ∧ 2 * Fintype.card (Tri q) = q * (q + 1) := by
  have hw : triangleTree q = triangleTreeFrom q (q - 1) ⟨0, by omega⟩ ⟨0, by simp⟩ := by
    simp only [triangleTree, show 0 < q by omega, ↓reduceDIte]
  refine ⟨fun x => ?_, fun S hS b => ⟨triangleAdversaryWord S b, fun x hx => ?_⟩, ?_⟩
  · rw [hw, triangleTreeFrom_cost]
    · omega
    · show 0 + (q - 1) + 1 = q
      omega
  · have hx' : ∀ s ∉ S, x s = triangleAdversaryWord S b s := by
      intro s hs
      by_contra hne
      have : s ∈ univ.filter fun i => i ∉ S ∧ x i ≠ triangleAdversaryWord S b i := by simp [hs, hne]
      have h0 := card_pos.mpr ⟨s, this⟩
      unfold distOff at hx
      omega
    rw [hw]
    refine triangleTreeFrom_safe S b x hx' (q - 1) _ _ ?_ fun h0 => ?_
    · show 0 + (q - 1) + 1 = q
      omega
    have hc := badSet_card S (q - 1) 0 ⟨0, h0⟩
    have : (S.filter fun s => 0 ≤ s.1.val).card ≤ S.card := card_filter_le _ _
    have hpos : 0 < (badSet S (q - 1) 0).card := card_pos.mpr ⟨0, h0⟩
    omega
  · rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [Fin.sum_univ_eq_sum_range (fun i => i + 1) q, two_mul_sum_range_succ]

end B0113
