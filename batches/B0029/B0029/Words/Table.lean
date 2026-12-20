module

public import B0029.Words.Complete

@[expose] public section

namespace B0029.Words

instance (M : Automaton) (d limit q : ℕ) (s : Tag) : Decidable (Step M d limit q s) := by
  unfold Step
  infer_instance

instance (M : Automaton) (d limit offset q : ℕ) : Decidable (Safe M d limit offset q) := by
  unfold Safe
  infer_instance

instance (M : Automaton) (D : Tracker) (d limit i : ℕ) (b : Bool) :
    Decidable (Tracks M D d limit i b) := by
  unfold Tracks
  infer_instance

instance (M : Automaton) (D : Tracker) (d limit i : ℕ) :
    Decidable (Consistent M D d limit i) := by
  unfold Consistent
  infer_instance

def field (z b w : ℕ) := (z >>> b) % (2 ^ w)

def automaton (w : ℕ) (row : ℕ → ℕ) : Automaton where
  go q s := field (row q) (match s with | .no => 0 | .yes => w | .free => 2 * w) w
  final q := field (row q) (3 * w) 1 == 1
  forced q := field (row q) (3 * w + 1) 3
  potential q := field (row q) (3 * w + 4) 6

def unpack (w : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, z =>
    let q := field z 0 w
    if q = 0 then [] else q :: unpack w k (z >>> w)

def tracker (w : ℕ) (row : ℕ → ℕ) : Tracker where
  live i := unpack w (2 * w) (row i >>> (2 * w + 4))
  seen i := field (row i) (2 * w) 2
  next i b := field (row i) (if b then w else 0) w

def every (P : ℕ → Prop) [DecidablePred P] : ℕ → Bool
  | 0 => true
  | n + 1 => decide (P n) && every P n

theorem of_every {P : ℕ → Prop} [DecidablePred P] {n : ℕ} (yes : every P n = true) :
    ∀ q < n, P q := by
  induction n with
  | zero => intro q h; omega
  | succ n ih =>
    rw [every, Bool.and_eq_true, decide_eq_true_eq] at yes
    intro q small
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ small) with lt|rfl
    · exact ih yes.2 q lt
    exact yes.1

def Window (P : ℕ → Prop) (lo hi : ℕ) := ∀ i, lo ≤ i → i < hi → P i

theorem window {P : ℕ → Prop} [DecidablePred P] {lo hi : ℕ}
    (yes : every (fun i => P (lo + i)) (hi - lo) = true) : Window P lo hi := by
  intro i left right
  have := of_every yes (i - lo) (by omega)
  rwa [Nat.add_sub_of_le left] at this

theorem Window.append {P : ℕ → Prop} {a b c : ℕ}
    (x : Window P a b) (y : Window P b c) : Window P a c := by
  intro i left right
  rcases Nat.lt_or_ge i b with lt|ge
  · exact x i left lt
  exact y i ge right

theorem Window.all {P : ℕ → Prop} {n : ℕ} (h : Window P 0 n) :
    ∀ q < n, P q := fun q => h q (Nat.zero_le _)

def readRow (size table i : ℕ) := field table (size * i) size

def glue (w : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => x + (glue w xs <<< w)

end B0029.Words
