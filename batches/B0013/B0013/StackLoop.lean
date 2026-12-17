module

public import B0013.StackAtoms

@[expose] public section

namespace B0013.Machine.Stack

open Bits

variable {E S A : Type} [Binary E] [Binary S] [Binary A]

def waiting (e : E) (s : S) (xs : List A) (w r : Word) : State :=
  (encode xs ++ w, (encode s).reverse, [], encode (encode e) ++ r)

def enter (E S : Type) [Binary E] [Binary S] :=
  seq (duplicate E) (seq (transfer .discard E) (transfer .temp S))

theorem enter_run (e : E) (s : S) (xs : List A) (w r : Word) :
    Runs (enter E S) (encode (e, s, xs) ++ w, [], [], r) (waiting e s xs w r)
      (6 * width e + 2 * width s + 2) := by
  let tail := encode xs ++ w
  have a := duplicate_run e (encode s ++ tail) r
  have b := erase e (encode s ++ tail) [] [] (encode (encode e) ++ r)
  have c := move s tail [] [] (encode (encode e) ++ r)
  rw [List.append_nil] at c
  rw [enc_pair, enc_pair, List.append_assoc, List.append_assoc]
  exact (then_run a (then_run b c)).mono (by omega)

def round (E S : Type) [Binary E] [Binary S] (p : Block) :=
  seq (data pop) (seq restore (seq recover (seq (duplicate E) (seq p (transfer .temp S)))))

def leave := seq (data pop) (seq restore (unpackSave false))

theorem leave_run (e : E) (s : S) (w r : Word) :
    Runs leave (waiting e s ([] : List A) w r) (encode s ++ w, [], [], r)
      (2 * width s + 3 * width e + 4) := by
  let frame := encode (encode e) ++ r
  have a := data_run pop (false::w) (encode s).reverse [] frame
  have b := restore_run (encode s) w [] frame
  have c := unpack_run false (encode e) (encode s ++ w) [] [] r
  exact (then_run a (then_run b c)).mono (by unfold width; omega)

variable {step : E × S × A → S} {time : E × S × A → Nat} {p : Block} {k : Nat}
    (source : Bits.Runs step time) (compiled : Implements p step time k)

include source compiled in
theorem round_run (e : E) (s : S) (x : A) (xs : List A) (w r : Word) :
    let a := (e, s, x)
    ∃ n, Runs (round E S p) (waiting e s (x::xs) w r) (waiting e (step a) xs w r) n ∧
      n + 1 ≤ (k + 12) * (1 + 2 * width a + time a) := by
  intro a
  let rest := encode xs ++ w
  let tail := encode x ++ rest
  let frame := encode (encode e) ++ r
  have h₀ := data_run pop (true :: tail) (encode s).reverse [] frame
  have h₁ := restore_run (encode s) tail [] frame
  have h₂ := recover_run (encode e) (encode s ++ tail) r
  have h₃ := duplicate_run e (encode s ++ tail) r
  have h₄ := compiled (e, s, x) rest frame
  rw [enc_pair, enc_pair, List.append_assoc, List.append_assoc] at h₄
  have h₅ := move (step a) rest [] [] frame
  rw [List.append_nil] at h₅
  have h := then_run h₀ (then_run h₁ (then_run h₂ (then_run h₃ (then_run h₄ h₅))))
  unfold waiting
  rw [enc_cons, List.cons_append, List.append_assoc]
  refine ⟨_, h, ?_⟩
  have out := output_le source a
  have le : k * (width a + time a + 1) ≤ k * (1 + 2 * width a + time a) :=
    Nat.mul_le_mul_left _ (by omega)
  rw [Nat.add_mul]
  change 1 + (2 * width s + 1 + (5 * width e + 3 + (4 * width e + 2 +
    (k * (width a + time a + 1) + 2 * width (step a))))) + 1 ≤ _
  have hs : width e + (width s + width x) = width a := by simp [a]
  omega

include source compiled in
theorem repeat_run (e : E) (s : S) (xs : List A) (w r : Word) :
    let out := loop step (e, s, xs)
    ∃ n, Runs (repeatWhile marked (round E S p)) (waiting e s xs w r)
      (waiting e out ([] : List A) w r) n ∧
      n + 2 * width out ≤ (k+12) * loopCost step time e s xs := by
  induction xs generalizing s with
  | nil =>
    refine ⟨1, stop rfl, ?_⟩
    simp only [loop, List.foldl_nil, loopCost, Nat.add_mul]
    omega
  | cons x xs ih =>
    obtain ⟨m, hr, br⟩ := round_run source compiled e s x xs w r
    obtain ⟨n, hs, bs⟩ := ih (step (e, s, x))
    refine ⟨m+n+1, again rfl hr hs, ?_⟩
    rw [loopCost, Nat.mul_add]
    simp only [loop, List.foldl_cons] at bs ⊢
    omega

include source compiled in
theorem lower_loop : Compiled (loop step)
    (fun q => loopCost step time q.1 q.2.1 q.2.2) := by
  refine ⟨seq (enter E S) (seq (repeatWhile marked (round E S p)) leave), k+12, ?_⟩
  rintro ⟨e, s, xs⟩ w r
  obtain ⟨n, h, bound⟩ := repeat_run source compiled e s xs w r
  have run := then_run (enter_run e s xs w r) (then_run h (leave_run (A := A) e _ w r))
  apply run.mono
  simp only [width_pair]
  rw [Nat.mul_add, Nat.mul_add, Nat.add_mul k 12 (width e + _)]
  omega

end B0013.Machine.Stack
