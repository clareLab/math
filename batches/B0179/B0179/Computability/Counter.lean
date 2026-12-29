module

public import B0179.Computability.Recursion
public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace B0179

inductive Counter where
  | skip
  | inc (i : ℕ)
  | seq (p q : Counter)
  | loop (i : ℕ) (p : Counter)
  | write (i : ℕ)

namespace Counter

open Loop (Store AgreesBelow)
open Function

inductive Runs : Counter → Store → Store → ℝ → ℝ → Prop where
  | skip (s x) : Runs skip s s x x
  | inc (i) (s : Store) (x) : Runs (inc i) s (update s i (s i + 1)) x x
  | seq {p q s t u x y z} :
      Runs p s t x y → Runs q t u y z → Runs (seq p q) s u x z
  | stop {i p} {s : Store} {x} : s i = 0 → Runs (loop i p) s s x x
  | step {i p} {s : Store} {t u x y z} : 0 < s i → Runs p (update s i (s i - 1)) t x y →
      Runs (loop i p) t u y z → Runs (loop i p) s u x z
  | write {i} {s : Store} {x y} : s i ≤ 1 → 2 * x = (s i : ℝ) + y → Runs (write i) s s x y

def OutputFree (p : Counter) (s t : Store) : Prop := ∀ x : ℝ, Runs p s t x x

theorem OutputFree.seq {p q : Counter} {s t u : Store} (h : OutputFree p s t)
    (k : OutputFree q t u) : OutputFree (p.seq q) s u :=
  fun x => .seq (h x) (k x)

theorem countdown (i : ℕ) (p : Counter) (a : ℕ → Store) (k : ℕ)
    (hi : ∀ j, a j i = j)
    (h : ∀ j, OutputFree p (update (a (j + 1)) i j) (a j)) :
    OutputFree (loop i p) (a k) (a 0) := by
  induction k with
  | zero => exact fun _ => .stop (hi 0)
  | succ k ih =>
    intro x
    refine Runs.step (by rw [hi]; exact Nat.succ_pos _) ?_ (ih x)
    rw [hi, Nat.add_sub_cancel]
    exact h k x

theorem clear (s : Store) (i : ℕ) : OutputFree (loop i skip) s (update s i 0) := by
  simpa only [update_eq_self] using countdown i skip (update s i) (s i)
    (fun _ => update_self ..) (fun j x => by rw [update_idem]; exact .skip _ _)

def transfer (i j k : ℕ) := loop i (seq (inc j) (inc k))

theorem transfer_runs (s : Store) {i j k : ℕ} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    OutputFree (transfer i j k) s
      (update (update (update s i 0) j (s j + s i)) k (s k + s i)) := by
  suffices ∀ n : ℕ, ∀ t : Store, t i = n → OutputFree (transfer i j k) t
      (update (update (update t i 0) j (t j + n)) k (t k + n)) from this _ s rfl
  intro n
  induction n with
  | zero =>
    intro t ht
    rw [Nat.add_zero, Nat.add_zero, ← ht, update_eq_self, update_eq_self, update_eq_self]
    exact fun _ => .stop ht
  | succ n ih =>
    intro t ht x
    let u := update t i (t i - 1)
    let v := update u j (u j + 1)
    let w := update v k (v k + 1)
    have hw : w i = n := by simp [w, v, u, hij, hik, ht]
    have he : update (update (update w i 0) j (w j + n)) k (w k + n) =
        update (update (update t i 0) j (t j + (n + 1))) k (t k + (n + 1)) := by
      funext a
      by_cases h : a = k
      · simp [h, w, v, u, hik.symm, hjk.symm, Nat.add_assoc, Nat.add_comm 1]
      by_cases h' : a = j
      · simp [h', w, v, u, hjk, hij.symm, Nat.add_assoc, Nat.add_comm 1]
      by_cases h'' : a = i
      · simp [h'', hij, hik]
      simp [w, v, u, h, h', h'']
    rw [← he]
    exact .step (by omega) (.seq (.inc ..) (.inc ..)) (ih w hw x)

theorem copy {i j b : ℕ} (hi : i < b) (hj : j < b) :
    ∃ p : Counter, ∀ s : Store, ∃ t, OutputFree p s t ∧ AgreesBelow b (update s i (s j)) t := by
  by_cases h : i = j
  · subst j
    refine ⟨skip, fun s => ⟨s, fun x => .skip s x, ?_⟩⟩
    rw [update_eq_self]
    exact fun _ _ => rfl
  refine ⟨seq (loop i skip) (seq (loop b skip)
    (seq (transfer j i b) (transfer b j (b + 1)))), fun s => ?_⟩
  let t := update (update s i 0) b 0
  let u := update (update (update t j 0) i (t i + t j)) b (t b + t j)
  have h' : j ≠ i := Ne.symm h
  have h₁ := transfer_runs t h' hj.ne hi.ne
  have h₂ := transfer_runs u hj.ne' (Nat.lt_succ_self b).ne (by omega : j ≠ b + 1)
  refine ⟨_, (clear s i).seq ((clear _ b).seq (h₁.seq h₂)), fun a ha => ?_⟩
  rw [update_of_ne (by omega : a ≠ b + 1)]
  by_cases hj' : a = j
  · simp [hj', u, t, hj.ne, h']
  by_cases h'' : a = i
  · simp [h'', u, t, hi.ne, h, hj.ne, h']
  simp [u, t, ha.ne, hj', h'']

end Counter

end B0179
