module

public import B0013.StackLoop

@[expose] public section

namespace B0013.Machine

open Bits Polynomial

namespace Stack

variable {A B D : Type} [Binary A] [Binary B] [Binary D]

theorem lower_comp {f : A → B} {g : B → D} {t u} (source : Bits.Runs f t)
    (hf : Compiled f t) (hg : Compiled g u) :
    Compiled (fun x => g (f x)) (fun x => t x + u (f x)) := by
  obtain ⟨p, k, hp⟩ := hf
  obtain ⟨q, l, hq⟩ := hg
  refine ⟨seq p q, k+l, fun x w s => ?_⟩
  apply (then_run (hp x w s) (hq (f x) w s)).mono
  have := Bits.output_le source x
  rw [Nat.add_mul]
  dsimp only
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ (by omega))

theorem lower_pair {f : A → B} {g : A → D} {t u} (hf : Compiled f t) (hg : Compiled g u) :
    Compiled (fun x => (f x, g x)) (fun x => 2 * width x + t x + u x) := by
  obtain ⟨p, k, hp⟩ := hf
  obtain ⟨q, l, hq⟩ := hg
  refine ⟨seq (duplicate A) (seq q (seq recover p)), k+l+5, fun x w s => ?_⟩
  have a := duplicate_run x w s
  have b := hq x w (encode (encode x) ++ s)
  have c := recover_run (encode x) (encode (g x) ++ w) s
  have d := hp x (encode (g x) ++ w) s
  rw [Bits.enc_pair, List.append_assoc]
  apply (then_run a (then_run b (then_run c d))).mono
  rw [Nat.add_mul, Nat.add_mul]
  let n := width x + (2 * width x + t x + u x) + 1
  have h₁ : k * (width x + t x + 1) ≤ k * n := Nat.mul_le_mul_left _ (by unfold n; omega)
  have h₂ : l * (width x + u x + 1) ≤ l * n := Nat.mul_le_mul_left _ (by unfold n; omega)
  dsimp only
  unfold n at h₁ h₂
  unfold width at *
  omega

theorem lower {f : A → B} {t} (h : Bits.Runs f t) : Compiled f t := by
  induction h with
  | atom h => exact primitive h
  | comp h _ hf hg => exact lower_comp h hf hg
  | pair _ _ hf hg => exact lower_pair hf hg
  | iter h body =>
    obtain ⟨_, _, prog⟩ := body
    exact lower_loop h prog

def takeAll := repeatWhile (fun h => h.1.isSome) (pass .temp)

theorem takeAll_run (x t : Word) :
    Runs takeAll (x, t, [], []) ([], x.reverse ++ t, [], []) (2*x.length+1) := by
  induction x generalizing t with
  | nil => exact stop rfl
  | cons b x ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      show 2*(x.length+1)+1 = 1+(2*x.length+1)+1 by omega]
    exact again rfl (.step rfl .done) (ih (b::t))

def frame := seq takeAll enclose

theorem frame_run (x : Word) :
    Runs frame (x, [], [], []) (encode x, [], [], []) (4*x.length+3) := by
  have a := takeAll_run x []
  rw [List.append_nil] at a
  have h := then_run a (enclose_run x [] [])
  rw [List.append_nil] at h
  exact h.mono (by omega)

def unframe := seq (read Reader.bit) (seq (atom fun _ => (stay, stay, pop, stay)) restore)

theorem unframe_run (x : Word) :
    Runs unframe (encode x, [], [], []) (x, [], [], []) (4*(encode x).length+3) := by
  have a := read_path Reader.bit (some (some Reader.bit.start)) x [] [] []
  simp only [List.append_nil] at a
  have b := restore_run x [] [] []
  rw [List.append_nil] at b
  have h : Runs unframe
      (encode x, [], [], []) (x, [], [], []) (2*x.length+1+(1+(2*x.length+1))) :=
    then_run a (then_run (.step rfl .done) b)
  apply h.mono
  have le : x.length ≤ (encode x).length := length_le_width x
  omega

end Stack

variable {A B : Type} [Binary A] [Binary B]

theorem poly_block {f : A → B} (h : Poly f) :
    ∃ (block : Stack.Block) (q : Polynomial Nat), ∀ x,
      Stack.Runs block (encode x, [], [], []) (encode (f x), [], [], [])
        (q.eval (encode x).length) := by
  obtain ⟨t, p, prog, bound⟩ := h
  obtain ⟨block, k, run⟩ := Stack.lower prog
  refine ⟨block, C k * (X + p + 1), ?_⟩
  intro x
  have h := run x [] []
  rw [List.append_nil, List.append_nil] at h
  apply h.mono
  simp only [eval_mul, eval_C, eval_add, eval_X, eval_one]
  have := bound x
  unfold width at *
  exact Nat.mul_le_mul_left _ (by omega)

end B0013.Machine
