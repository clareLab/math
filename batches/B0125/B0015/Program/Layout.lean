module

public import B0015.Program.Least
public import B0015.Program.Iter
public import B0015.Concrete.Steps

@[expose] public section

namespace B0015.Poly

open B0015.Statements B0015

def grid (A n : ℕ) (g : ℕ → ℕ → ℕ) : List ℕ :=
  (List.range A).flatMap fun a => (List.range n).map (g a)

theorem grid_zero (n : ℕ) (g : ℕ → ℕ → ℕ) : grid 0 n g = [] := rfl

theorem grid_succ (A n : ℕ) (g : ℕ → ℕ → ℕ) :
    grid (A + 1) n g = grid A n g ++ (List.range n).map (g A) := by
  simp [grid, List.range_succ, List.flatMap_append]

theorem grid_length (A n : ℕ) (g : ℕ → ℕ → ℕ) : (grid A n g).length = A * n := by
  induction A with
  | zero => simp [grid_zero]
  | succ A ih =>
    rw [grid_succ, List.length_append, ih, List.length_map, List.length_range, Nat.succ_mul]

theorem cell_lt {a A n i : ℕ} (ha : a < A) (hi : i < n) : a * n + i < A * n := by
  have h := Nat.mul_le_mul_right n (Nat.succ_le_of_lt ha)
  rw [Nat.succ_mul] at h
  omega

theorem grid_getD (n : ℕ) (g : ℕ → ℕ → ℕ) {a i : ℕ} (hi : i < n) :
    ∀ A, a < A → (grid A n g).getD (a * n + i) 0 = g a i
  | 0, h => absurd h (Nat.not_lt_zero _)
  | A + 1, h => by
    rw [grid_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h' | h'
    · have hl : a * n + i < (grid A n g).length := by
        rw [grid_length]
        exact cell_lt h' hi
      rw [List.getD_append _ _ _ _ hl]
      exact grid_getD n g hi A h'
    · subst h'
      rw [List.getD_append_right _ _ _ _ (by rw [grid_length]; omega), grid_length,
        show a * n + i - a * n = i by omega]
      simp [List.getD_eq_getElem?_getD, hi]

theorem grid_congr {A n : ℕ} {g g' : ℕ → ℕ → ℕ} (h : ∀ a < A, ∀ i < n, g a i = g' a i) :
    grid A n g = grid A n g' := by
  induction A with
  | zero => rfl
  | succ A ih =>
    rw [grid_succ, grid_succ, ih (fun a ha i hi => h a (by omega) i hi)]
    congr 1
    exact List.map_congr_left (fun i hi => h A (by omega) i (List.mem_range.mp hi))

theorem grid_enc {A n : ℕ} {g : ℕ → ℕ → ℕ} (h : ∀ a i, g a i ≤ 1) :
    (encNats (grid A n g)).length ≤ A * n * 2 := by
  have hx : ∀ x ∈ grid A n g, x ≤ 1 := by
    intro x hx
    simp only [grid, List.mem_flatMap, List.mem_map] at hx
    obtain ⟨a, _, i, _, rfl⟩ := hx
    exact h a i
  have := encNats_length_le hx
  rwa [grid_length] at this

def bits (n : ℕ) (ws : List Word) : List ℕ :=
  grid ws.length n fun a i => bitNat (wordBit (ws.getD a []) i)

theorem bits_nil (n : ℕ) : bits n [] = [] := rfl

theorem bits_length (n : ℕ) (ws : List Word) : (bits n ws).length = ws.length * n :=
  grid_length _ _ _

theorem bits_getD (n : ℕ) (ws : List Word) {a i : ℕ} (ha : a < ws.length) (hi : i < n) :
    (bits n ws).getD (a * n + i) 0 = bitNat (wordBit (ws.getD a []) i) :=
  grid_getD n _ hi _ ha

theorem bits_enc (n : ℕ) (ws : List Word) : (encNats (bits n ws)).length ≤ ws.length * n * 2 :=
  grid_enc (fun _ _ => bitNat_le_one _)

def fFlag : Option (List Word × ℕ) → ℕ
  | none => 0
  | some _ => 1

def fRound : Option (List Word × ℕ) → ℕ
  | none => 0
  | some e => e.2

def fRows : Option (List Word × ℕ) → List Word
  | none => []
  | some e => e.1

def topOf (n goal : ℕ) (s : Search.Config) : List ℕ :=
  [n, goal, s.round, s.count, s.todo.length, s.kept.length, fFlag s.found, fRound s.found,
    (fRows s.found).length]

def encCfg (n goal : ℕ) (s : Search.Config) : List ℕ :=
  topOf n goal s ++ (bits n s.todo ++ (bits n s.kept ++ bits n (fRows s.found)))

theorem topOf_length (n goal : ℕ) (s : Search.Config) : (topOf n goal s).length = 9 := rfl

theorem getD_skip (A B : List ℕ) (j : ℕ) : (A ++ B).getD (A.length + j) 0 = B.getD j 0 := by
  rw [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]

theorem getD_keep (A B : List ℕ) {j : ℕ} (h : j < A.length) :
    (A ++ B).getD j 0 = A.getD j 0 :=
  List.getD_append _ _ _ _ h

theorem enc_top (n goal : ℕ) (s : Search.Config) {k : ℕ} (hk : k < 9) :
    (encCfg n goal s).getD k 0 = (topOf n goal s).getD k 0 :=
  getD_keep _ _ hk

theorem enc_todo {n goal : ℕ} {s : Search.Config} {a i : ℕ} (ha : a < s.todo.length)
    (hi : i < n) :
    (encCfg n goal s).getD (9 + (a * n + i)) 0 = bitNat (wordBit (s.todo.getD a []) i) := by
  have hl : a * n + i < (bits n s.todo).length := by
    rw [bits_length]
    exact cell_lt ha hi
  rw [show 9 + (a * n + i) = (topOf n goal s).length + (a * n + i) from rfl, encCfg,
    getD_skip, getD_keep _ _ hl, bits_getD n _ ha hi]

theorem enc_kept {n goal : ℕ} {s : Search.Config} {a i : ℕ} (ha : a < s.kept.length)
    (hi : i < n) :
    (encCfg n goal s).getD (9 + s.todo.length * n + (a * n + i)) 0 =
      bitNat (wordBit (s.kept.getD a []) i) := by
  have hl : a * n + i < (bits n s.kept).length := by
    rw [bits_length]
    exact cell_lt ha hi
  rw [show 9 + s.todo.length * n + (a * n + i) =
      (topOf n goal s).length + ((bits n s.todo).length + (a * n + i)) by
      rw [topOf_length, bits_length]; omega,
    encCfg, getD_skip, getD_skip, getD_keep _ _ hl, bits_getD n _ ha hi]

theorem enc_found {n goal : ℕ} {s : Search.Config} {a i : ℕ}
    (ha : a < (fRows s.found).length) (hi : i < n) :
    (encCfg n goal s).getD (9 + s.todo.length * n + s.kept.length * n + (a * n + i)) 0 =
      bitNat (wordBit ((fRows s.found).getD a []) i) := by
  rw [show 9 + s.todo.length * n + s.kept.length * n + (a * n + i) =
      (topOf n goal s).length + ((bits n s.todo).length + ((bits n s.kept).length +
        (a * n + i))) by
      rw [topOf_length, bits_length, bits_length]; omega,
    encCfg, getD_skip, getD_skip, getD_skip, bits_getD n _ ha hi]

theorem wordBit_set (w : Word) {r : ℕ} (b : Bool) (i : ℕ) (hr : r < w.length) :
    wordBit (w.set r b) i = if i = r then b else wordBit w i := by
  unfold wordBit
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : i = r
  · subst h
    simp [hr]
  · simp [Ne.symm h, h]

theorem length_children (r : ℕ) (ws : List Word) :
    (ws.flatMap (Search.childrenAt r)).length = 2 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [List.flatMap_cons, List.length_append, ih]
    simp [Search.childrenAt]
    omega

theorem getD_children (r : ℕ) : ∀ (ws : List Word) (a : ℕ), a < 2 * ws.length →
    (ws.flatMap (Search.childrenAt r)).getD a [] = (ws.getD (a / 2) []).set r (a % 2 == 1)
  | [], a, h => absurd h (by simp)
  | w :: ws, 0, _ => by simp [Search.childrenAt]
  | w :: ws, 1, _ => by simp [Search.childrenAt]
  | w :: ws, a + 2, h => by
    have ih := getD_children r ws a (by simp at h; omega)
    simp only [List.flatMap_cons, Search.childrenAt, List.cons_append, List.nil_append,
      List.getD_cons_succ, ih]
    rw [show (a + 2) / 2 = a / 2 + 1 by omega, show (a + 2) % 2 = a % 2 by omega,
      List.getD_cons_succ]

theorem bitNat_mod (a : ℕ) : bitNat (a % 2 == 1) = a % 2 := by
  rcases Nat.mod_two_eq_zero_or_one a with h | h <;> simp [h, bitNat]

theorem getD_eraseIdx (l : List Word) (e a : ℕ) :
    (l.eraseIdx e).getD a [] = l.getD (if a < e then a else a + 1) [] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eraseIdx]
  split_ifs <;> rw [List.getD_eq_getElem?_getD]

end B0015.Poly
