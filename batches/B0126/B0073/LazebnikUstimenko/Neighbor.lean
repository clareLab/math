module

public import B0073.LazebnikUstimenko.Girth

@[expose] public section

namespace B0073

variable {F : Type*} [Field F]

def rightNeighbor (l : ℕ → F) (y : F) : ℕ → F
  | 0 => y
  | 1 => 0
  | t + 2 => -l (t + 2) +
      if (t + 2) % 4 = 2 ∨ (t + 2) % 4 = 3 then y * l t else l 0 * rightNeighbor l y t

def leftNeighbor (r : ℕ → F) (x : F) : ℕ → F
  | 0 => x
  | 1 => -r 2 + r 0 * x
  | t + 2 => -r (t + 2) +
      if (t + 2) % 4 = 2 ∨ (t + 2) % 4 = 3 then r 0 * leftNeighbor r x t else x * r t

theorem isIncident_rightNeighbor (k : ℕ) (l : ℕ → F) (y : F) :
    IsIncident k l (rightNeighbor l y) := by
  intro i hi _
  obtain ⟨t, rfl⟩ : ∃ t, i = t + 2 := ⟨i - 2, by omega⟩
  rw [Nat.add_sub_cancel]
  simp only [rightNeighbor]
  split_ifs <;> ring

theorem isIncident_leftNeighbor (k : ℕ) (r : ℕ → F) (x : F) :
    IsIncident k (leftNeighbor r x) r := by
  intro i hi _
  obtain ⟨t, rfl⟩ : ∃ t, i = t + 2 := ⟨i - 2, by omega⟩
  rw [Nat.add_sub_cancel]
  simp only [leftNeighbor]
  split_ifs <;> ring

theorem rightNeighbor_one (l : ℕ → F) (y : F) : rightNeighbor l y 1 = 0 := rfl

theorem rightNeighbor_zero (l : ℕ → F) (y : F) : rightNeighbor l y 0 = y := rfl

theorem leftNeighbor_zero (r : ℕ → F) (x : F) : leftNeighbor r x 0 = x := rfl

theorem leftNeighbor_one (r : ℕ → F) (x : F) : leftNeighbor r x 1 = leftNeighbor r x 2 := by
  simp only [leftNeighbor]
  norm_num

theorem coordinate_restrict {k : ℕ} (f : ℕ → F) (t : ℕ) :
    coordinate (fun i : Fin (k + 1) => f i) t = if t ≤ k then f t else 0 := by
  unfold coordinate
  split_ifs with h h' h' <;> first | rfl | omega

def rightNeighborVertex {k : ℕ} (l : Fin (k + 1) → F) (y : F) :
    {r : Fin (k + 1) → F // coordinate r 1 = 0} :=
  ⟨fun i => rightNeighbor (coordinate l) y i, by
    rw [coordinate_restrict, rightNeighbor_one]
    split_ifs <;> rfl⟩

def leftNeighborSequence (k : ℕ) (r : ℕ → F) (x : F) (t : ℕ) : F :=
  if t = 1 ∧ k < 2 then 0 else leftNeighbor r x t

def leftNeighborVertex {k : ℕ} (r : Fin (k + 1) → F) (x : F) :
    {l : Fin (k + 1) → F // coordinate l 1 = coordinate l 2} :=
  ⟨fun i => leftNeighborSequence k (coordinate r) x i, by
    rw [coordinate_restrict, coordinate_restrict]
    unfold leftNeighborSequence
    rw [leftNeighbor_one]
    split_ifs <;> first | rfl | omega⟩

theorem coordinate_rightNeighborVertex {k : ℕ} (l : Fin (k + 1) → F) (y : F) {t : ℕ}
    (ht : t ≤ k) : coordinate (rightNeighborVertex l y).1 t = rightNeighbor (coordinate l) y t := by
  show coordinate (fun i : Fin (k + 1) => rightNeighbor (coordinate l) y i) t = _
  rw [coordinate_restrict, ite_eq_left ht]

theorem coordinate_leftNeighborVertex {k : ℕ} (hk : 2 ≤ k) (r : Fin (k + 1) → F) (x : F)
    {t : ℕ} (ht : t ≤ k) :
    coordinate (leftNeighborVertex r x).1 t = leftNeighbor (coordinate r) x t := by
  show coordinate (fun i : Fin (k + 1) => leftNeighborSequence k (coordinate r) x i) t = _
  rw [coordinate_restrict, ite_eq_left ht, leftNeighborSequence, ite_eq_right (by omega)]

theorem isIncident_of_eq_on {k : ℕ} {l l' r r' : ℕ → F} (h : IsIncident k l r)
    (hl : ∀ t, t ≤ k → l t = l' t) (hr : ∀ t, t ≤ k → r t = r' t) : IsIncident k l' r' := by
  intro i hi hik
  rw [← hl i hik, ← hr i hik, ← hl 0 (by omega), ← hr 0 (by omega), ← hl (i - 2) (by omega),
    ← hr (i - 2) (by omega)]
  exact h i hi hik

theorem adj_rightNeighborVertex {k : ℕ}
    (l : {l : Fin (k + 1) → F // coordinate l 1 = coordinate l 2}) (y : F) :
    (lazebnikUstimenko F k).Adj (.inl l) (.inr (rightNeighborVertex l.1 y)) := by
  rw [lazebnikUstimenko_adj_inl_inr]
  exact isIncident_of_eq_on (isIncident_rightNeighbor k _ y) (fun _ _ => rfl)
    fun t ht => (coordinate_rightNeighborVertex l.1 y ht).symm

theorem adj_leftNeighborVertex {k : ℕ} (hk : 2 ≤ k)
    (r : {r : Fin (k + 1) → F // coordinate r 1 = 0}) (x : F) :
    (lazebnikUstimenko F k).Adj (.inl (leftNeighborVertex r.1 x)) (.inr r) := by
  rw [lazebnikUstimenko_adj_inl_inr]
  exact isIncident_of_eq_on (isIncident_leftNeighbor k _ x)
    (fun t ht => (coordinate_leftNeighborVertex hk r.1 x ht).symm) fun _ _ => rfl

theorem color_rightNeighborVertex {k : ℕ} (l : Fin (k + 1) → F) (y : F) :
    coordinate (rightNeighborVertex l y).1 0 = y := by
  rw [coordinate_rightNeighborVertex l y (Nat.zero_le _), rightNeighbor_zero]

theorem color_leftNeighborVertex {k : ℕ} (r : Fin (k + 1) → F) (x : F) :
    coordinate (leftNeighborVertex r x).1 0 = x := by
  show coordinate (fun i : Fin (k + 1) => leftNeighborSequence k (coordinate r) x i) 0 = _
  rw [coordinate_restrict, ite_eq_left (Nat.zero_le _), leftNeighborSequence,
    ite_eq_right (by omega), leftNeighbor_zero]

theorem eq_rightNeighborVertex {k : ℕ}
    {l : {l : Fin (k + 1) → F // coordinate l 1 = coordinate l 2}}
    {r : {r : Fin (k + 1) → F // coordinate r 1 = 0}}
    (h : (lazebnikUstimenko F k).Adj (.inl l) (.inr r)) :
    r = rightNeighborVertex l.1 (coordinate r.1 0) := by
  have h' := adj_rightNeighborVertex l (coordinate r.1 0)
  rw [lazebnikUstimenko_adj_inl_inr] at h h'
  exact Subtype.ext (eq_of_coordinate_eq (eq_of_isIncident_right r.2
    (rightNeighborVertex l.1 _).2 h h' (color_rightNeighborVertex l.1 _).symm))

theorem eq_leftNeighborVertex {k : ℕ} (hk : 2 ≤ k)
    {l : {l : Fin (k + 1) → F // coordinate l 1 = coordinate l 2}}
    {r : {r : Fin (k + 1) → F // coordinate r 1 = 0}}
    (h : (lazebnikUstimenko F k).Adj (.inl l) (.inr r)) :
    l = leftNeighborVertex r.1 (coordinate l.1 0) := by
  have h' := adj_leftNeighborVertex hk r (coordinate l.1 0)
  rw [lazebnikUstimenko_adj_inl_inr] at h h'
  exact Subtype.ext (eq_of_coordinate_eq (eq_of_isIncident_left hk l.2
    (leftNeighborVertex r.1 _).2 h h' (color_leftNeighborVertex r.1 _).symm))

theorem rightNeighborVertex_leftNeighborVertex {k : ℕ} (hk : 2 ≤ k)
    (r : {r : Fin (k + 1) → F // coordinate r 1 = 0}) (x : F) :
    rightNeighborVertex (leftNeighborVertex r.1 x).1 (coordinate r.1 0) = r :=
  (eq_rightNeighborVertex (adj_leftNeighborVertex hk r x)).symm

theorem leftNeighborVertex_rightNeighborVertex {k : ℕ} (hk : 2 ≤ k)
    (l : {l : Fin (k + 1) → F // coordinate l 1 = coordinate l 2}) (y : F) :
    leftNeighborVertex (rightNeighborVertex l.1 y).1 (coordinate l.1 0) = l :=
  (eq_leftNeighborVertex hk (adj_rightNeighborVertex l y)).symm

end B0073
