module

public import B0013.StackParse

@[expose] public section

namespace B0013.Machine.Stack

open Bits

variable {A B : Type} [Binary A] [Binary B]

def first (A B : Type) [Binary A] [Binary B] :=
  seq (transfer .temp A) (seq (transfer .discard B) restore)

theorem first_run (x : A) (y : B) (w s : Word) :
    Runs (first A B) (encode (x, y) ++ w, [], [], s) (encode x ++ w, [], [], s)
      (4 * width x + 2 * width y + 1) := by
  have a := move x (encode y ++ w) [] [] s
  rw [List.append_nil] at a
  have h := then_run a (then_run (erase y w _ _ _) (restore_run (encode x) w [] s))
  rw [enc_pair, List.append_assoc]
  exact h.mono (by unfold width; omega)

def enclose := seq (data (push [false])) (back frameBit (fun _ => []))

theorem enclose_run (x w s : Word) :
    Runs enclose (w, x.reverse, [], s) (encode x ++ w, [], [], s) (1+(2*x.length+1)) := by
  have b := back_run frameBit (fun _ => []) (false::w) x.reverse [] s
  simp only [List.reverse_reverse, List.length_reverse, flat_nil, List.nil_append] at b
  rw [← framed_bits, List.append_assoc]
  exact then_run (data_run (push [false]) w x.reverse [] s) b

def pack (A : Type) [Binary A] := seq (transfer .temp A) enclose

theorem pack_run (x : A) (w s : Word) :
    Runs (pack A) (encode x ++ w, [], [], s) (encode (encode x) ++ w, [], [], s)
      (4 * width x + 2) := by
  have h := move x w [] [] s
  rw [List.append_nil] at h
  exact (then_run h (enclose_run ..)).mono (by unfold width; omega)

def combine (A : Type) [Binary A] :=
  seq (transfer .temp (List A)) (seq (atom fun _ => (stay, pop, stay, stay)) restore)

theorem combine_run (xs ys : List A) (w s : Word) :
    Runs (combine A) (encode (xs, ys) ++ w, [], [], s) (encode (xs ++ ys) ++ w, [], [], s)
      (4 * width xs + 2) := by
  have last : ∃ t : Word, encode xs = t ++ [false] := by
    induction xs with
    | nil => exact ⟨[], rfl⟩
    | cons x xs ih =>
      obtain ⟨t, ht⟩ := ih
      exact ⟨true :: (encode x ++ t), by simp [enc_cons, ht]⟩
  obtain ⟨t, ht⟩ := last
  have a := move xs (encode ys ++ w) [] [] s
  rw [List.append_nil, ht, List.reverse_append] at a
  have b := restore_run t (encode ys ++ w) [] s
  rw [enc_pair, List.append_assoc, Bits.enc_append, ht, Bits.strip_append,
    List.append_assoc t (encode ys) w]
  have drop : Runs (atom fun _ => (stay, pop, stay, stay))
      (encode ys ++ w, false::t.reverse, [], s) (encode ys ++ w, t.reverse, [], s) 1 :=
    .step rfl .done
  exact (then_run a (then_run drop b)).mono (by unfold width; rw [ht, List.length_append]; omega)

def equal (A : Type) [Binary A] :=
  seq (transfer .temp A) (seq (transfer .other A) compareWords)

theorem equal_run (x y : A) (w s : Word) :
    Runs (equal A) (encode (x, y) ++ w, [], [], s)
      (encode (decide (encode x = encode y)) ++ w, [], [], s) (4 * width (x, y) + 4) := by
  have a := move x (encode y ++ w) [] [] s
  have b := moveOther y w (encode x).reverse [] s
  rw [List.append_nil] at a b
  have c := compare_run (encode x).reverse (encode y).reverse w s
  simp only [List.reverse_inj, List.length_reverse] at c
  rw [enc_pair, List.append_assoc, width_pair, enc_bit]
  exact (then_run a (then_run b c)).mono (by unfold width; dsimp; omega)

def Implements (p : Block) (f : A → B) (t : A → Nat) (k : Nat) : Prop :=
  ∀ (x : A) (w s : Word), Runs p (encode x ++ w, [], [], s) (encode (f x) ++ w, [], [], s)
    (k * (width x + t x + 1))

def Compiled (f : A → B) (t : A → Nat) : Prop := ∃ p k, Implements p f t k

theorem primitive {f : A → B} (h : Primitive f) :
    Compiled f (fun x => 1 + width x + width (f x)) := by
  cases h with
  | copy =>
    refine ⟨data stay, 1, fun x w s => ?_⟩
    exact (data_run stay _ _ _ _).mono (by omega)
  | @const A B _ _ b =>
    refine ⟨seq (transfer .discard A) (data (push (encode b))), 4, fun x w s => ?_⟩
    exact (then_run (erase x w [] [] s) (data_run _ _ _ _ _)).mono (by omega)
  | @left X Y _ _ =>
    refine ⟨first B Y, 4, ?_⟩
    rintro ⟨x, y⟩ w s
    exact (first_run x y w s).mono (by simp only [width_pair]; omega)
  | @right X Y _ _ =>
    refine ⟨transfer .discard X, 2, ?_⟩
    rintro ⟨x, y⟩ w s
    rw [enc_pair, List.append_assoc]
    exact (erase x _ _ _ _).mono (by simp only [width_pair]; omega)
  | @equal X _ =>
    refine ⟨equal X, 4, ?_⟩
    rintro ⟨x, y⟩ w s
    exact (equal_run x y w s).mono (by omega)
  | mux =>
    let drop := data pop
    refine ⟨branch marked (seq drop (first B B)) (seq drop (transfer .discard B)), 6, ?_⟩
    rintro ⟨b, x, y⟩ w s
    rw [enc_pair, enc_bit, List.singleton_append, List.cons_append]
    cases b
    · have h := then_run (data_run pop (false :: (encode (x, y) ++ w)) [] [] s)
        (show Runs (transfer .discard B) (encode (x, y) ++ w, [], [], s) (encode y ++ w, [], [], s)
          (2 * width x) by rw [enc_pair, List.append_assoc]; exact erase x _ _ _ _)
      exact (no (test := marked) (p := seq drop (first B B)) rfl h).mono
        (by simp only [width_pair, width_bit]; omega)
    · have h := then_run (data_run pop (true :: (encode (x, y) ++ w)) [] [] s)
        (first_run x y w s)
      exact (yes (test := marked) (q := seq drop (transfer .discard B)) rfl h).mono
        (by simp only [width_pair, width_bit]; omega)
  | cons =>
    refine ⟨data (push [true]), 1, ?_⟩
    rintro ⟨x, xs⟩ w s
    rw [enc_pair, enc_cons, List.cons_append]
    exact (data_run (push [true]) _ _ _ _).mono (by omega)
  | @append X _ =>
    refine ⟨combine X, 4, ?_⟩
    rintro ⟨xs, ys⟩ w s
    exact (combine_run xs ys w s).mono (by simp only [width_pair]; omega)
  | @tail X _ =>
    let drop := seq (data pop) (transfer .discard X)
    refine ⟨branch marked drop (data stay), 3, ?_⟩
    rintro (_ | ⟨x, xs⟩) w s
    · exact (no (test := marked) (p := drop) rfl (data_run stay (false::w) [] [] s)).mono (by omega)
    · have h := then_run (data_run pop (true :: (encode x ++ (encode xs ++ w))) [] [] s)
        (erase x (encode xs ++ w) [] [] s)
      rw [enc_cons, List.cons_append, List.append_assoc]
      exact (yes (test := marked) (q := data stay) rfl h).mono (by simp only [width_cons]; omega)
  | pack =>
    exact ⟨pack A, 4, fun x w s => (pack_run x w s).mono (by omega)⟩
  | @parse X _ a =>
    obtain ⟨r, ok⟩ := Reader.exists_reader (Binary.format (α := X))
    exact ⟨parse r a, 5, fun v w s => (parse_run r ok a v w s).mono (by rw [width_word]; omega)⟩

end B0013.Machine.Stack
