module

public import B0015.Indexing.Vars
public import B0015.Indexing.Relabel

@[expose] public section

namespace B0015.Search

open B0015.Statements

variable {n d : ℕ}

def lowAt (n d : ℕ) (z : Assignment) (t : ℕ) : Bool :=
  decide (2 * agreeAt n d z t + 2^d ≤ auxSize d + 3)

def lowTagAt (n d : ℕ) (z : Assignment) : ℕ :=
  ((List.range (width d)).find? (lowAt n d z)).getD 0

theorem tagIndex_zero :
    (tagIndex d ((fun _ => false), (fun _ => false), false)).val = 0 := by
  rw [tagIndex_val, binary_zero]
  simp [bitNat]

theorem find_range (p : ℕ → Bool) (b : ℕ) :
    (List.range b).find? p = ((List.finRange b).find? (p ∘ Fin.val)).map Fin.val := by
  rw [← map_val_finRange, List.find?_map]

theorem lowTag_index (z : Assignment) :
    (tagIndex d (lowTag (readAux n d z))).val = lowTagAt n d z := by
  have key : (fun t : Tag d => decide (score (readAux n d z) t ≤ 3 - (2:ℚ)^d)) ∘
      (tagIndex d).symm = lowAt n d z ∘ Fin.val := by
    funext i
    exact decide_eq_decide.mpr (low_iff (n := n) z i)
  unfold lowTag lowTagAt
  rw [find_range, each, List.find?_map, key]
  generalize (List.finRange (width d)).find? (lowAt n d z ∘ Fin.val) = o
  cases o with
  | none => exact tagIndex_zero
  | some i => simp

theorem lowTagAt_lt (z : Assignment) : lowTagAt n d z < width d := by
  rw [← lowTag_index (n := n)]
  exact (tagIndex d _).isLt

theorem lowTagAt_low (z : Assignment) : lowAt n d z (lowTagAt n d z) = true := by
  have h := lowTag_bound (readAux n d z)
  rw [← Equiv.symm_apply_apply (tagIndex d) (lowTag (readAux n d z)), low_iff] at h
  rw [← lowTag_index]
  exact decide_eq_true h

theorem lowTagAt_first (z : Assignment) {j : ℕ} (hj : j < lowTagAt n d z) :
    lowAt n d z j = false := by
  have lt := lowTagAt_lt (n := n) (d := d) z
  unfold lowTagAt at hj lt
  cases h : (List.range (width d)).find? (lowAt n d z) with
  | none =>
    rw [h] at hj
    exact absurd hj (Nat.not_lt_zero _)
  | some i =>
    rw [h] at hj
    obtain ⟨_, _, before⟩ := List.find?_range_eq_some.mp h
    simpa using before j hj

end B0015.Search
