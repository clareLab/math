module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import B0013.Binary

@[expose] public section

namespace B0013.Bits

open Polynomial

def unpack {A : Type} [Binary A] (fallback : A) (w : Word) : Bool × A :=
  match decode w with
  | none => (false, fallback)
  | some a => (true, a)

inductive Primitive : {A B : Type} → [Binary A] → [Binary B] → (A → B) → Prop
  | copy {A : Type} [Binary A] : Primitive (id : A → A)
  | const {A B : Type} [Binary A] [Binary B] (b : B) : Primitive (fun _ : A => b)
  | left {A B : Type} [Binary A] [Binary B] : Primitive (@Prod.fst A B)
  | right {A B : Type} [Binary A] [Binary B] : Primitive (@Prod.snd A B)
  | equal {A : Type} [Binary A] : Primitive (fun p : A × A => decide (encode p.1 = encode p.2))
  | mux {A : Type} [Binary A] : Primitive (fun p : Bool × A × A => if p.1 then p.2.1 else p.2.2)
  | cons {A : Type} [Binary A] : Primitive (fun p : A × List A => p.1 :: p.2)
  | append {A : Type} [Binary A] : Primitive (fun p : List A × List A => p.1 ++ p.2)
  | tail {A : Type} [Binary A] : Primitive (@List.tail A)
  | pack {A : Type} [Binary A] : Primitive (@encode A _)
  | parse {A : Type} [Binary A] (a : A) : Primitive (unpack a)

variable {A B D E S : Type}

def loop (step : E × S × A → S) (p : E × S × List A) : S :=
  p.2.2.foldl (fun s a => step (p.1, s, a)) p.2.1

def loopCost [Binary E] [Binary S] [Binary A] (step : E × S × A → S)
    (t : E × S × A → Nat) (e : E) (s : S) : List A → Nat
  | [] => 1 + width s
  | a :: xs => 1 + 2 * width (e, s, a) + t (e, s, a) + loopCost step t e (step (e, s, a)) xs

inductive Runs : {A B : Type} → [Binary A] → [Binary B] → (A → B) → (A → Nat) → Prop
  | atom {A B : Type} [Binary A] [Binary B] {f : A → B} (h : Primitive f) :
      Runs f (fun x => 1 + width x + width (f x))
  | comp {A B D : Type} [Binary A] [Binary B] [Binary D]
      {f : A → B} {g : B → D} {t u} (hf : Runs f t) (hg : Runs g u) :
      Runs (fun x => g (f x)) (fun x => t x + u (f x))
  | pair {A B D : Type} [Binary A] [Binary B] [Binary D]
      {f : A → B} {g : A → D} {t u} (hf : Runs f t) (hg : Runs g u) :
      Runs (fun x => (f x, g x)) (fun x => 2 * width x + t x + u x)
  | iter {E S A : Type} [Binary E] [Binary S] [Binary A] {step : E × S × A → S} {t}
      (body : Runs step t) :
      Runs (loop step) (fun p => loopCost step t p.1 p.2.1 p.2.2)

variable [Binary A] [Binary B] [Binary D] [Binary E] [Binary S]

def Poly (f : A → B) : Prop :=
  ∃ (t : A → Nat) (p : Polynomial Nat), Runs f t ∧ ∀ x, t x + width (f x) ≤ p.eval (width x)

theorem eval_mono (p : Polynomial Nat) {m n : Nat} (h : m ≤ n) : p.eval m ≤ p.eval n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [eval_add] using Nat.add_le_add hp hq
  | monomial i a =>
    simp only [eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

namespace Poly

theorem atom {f : A → B} (h : Primitive f) (k : Nat)
    (size : ∀ a, width (f a) ≤ 2 * width a + k) : Poly f := by
  refine ⟨_, 5 * X + C (2 * k + 1), .atom h, fun x => ?_⟩
  have := size x
  simp only [eval_add, eval_mul, eval_C, eval_ofNat, eval_X]
  omega

theorem ident : Poly (id : A → A) := atom .copy 0 fun a => by simp; omega

theorem const (b : B) : Poly (fun _ : A => b) := atom (.const _) (width b) fun _ => by omega

theorem fst : Poly (@Prod.fst A B) := atom .left 0 fun x => by simp; omega

theorem snd : Poly (@Prod.snd A B) := atom .right 0 fun x => by simp; omega

theorem comp {g : B → D} {f : A → B} (hg : Poly g) (hf : Poly f) :
    Poly (fun x => g (f x)) := by
  obtain ⟨t, p, ht, hp⟩ := hf
  obtain ⟨u, q, hu, hq⟩ := hg
  refine ⟨_, p + q.comp p, .comp ht hu, fun x => ?_⟩
  rw [eval_add, eval_comp, Nat.add_assoc]
  have h := hp x
  exact Nat.add_le_add (by omega) ((hq _).trans (eval_mono _ (by omega)))

theorem pair {f : A → B} {g : A → D} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => (f x, g x)) := by
  obtain ⟨t, p, ht, hp⟩ := hf
  obtain ⟨u, q, hu, hq⟩ := hg
  refine ⟨_, 2 * X + p + q, .pair ht hu, fun x => ?_⟩
  simp only [eval_add, eval_mul, eval_ofNat, eval_X, width_pair]
  have := hp x
  have := hq x
  omega

theorem congr {f g : A → B} (hf : Poly f) (h : ∀ x, f x = g x) : Poly g := funext h ▸ hf

theorem pack : Poly (@encode A _) := by
  apply atom .pack 1
  intro a
  rw [width_word]
  exact Nat.le_refl _

theorem parse (a : A) : Poly (unpack a) := by
  apply atom (.parse _) (width a + 1)
  intro w
  unfold unpack
  split
  · simp; omega
  · rename_i x h
    have eq : width x = w.length := congrArg List.length (decode_eq_some.mp h)
    simp only [width_word, width_pair, width_bit]
    omega

theorem equal [DecidableEq A] : Poly (fun p : A × A => decide (p.1 = p.2)) := by
  refine (atom (Primitive.equal (A := A)) 1 (fun _ => by rw [width_bit]; omega)).congr ?_
  intro p
  simp [encode_injective.eq_iff]

theorem mux : Poly (fun p : Bool × A × A => if p.1 then p.2.1 else p.2.2) := by
  apply atom .mux 0
  intro p
  split <;> simp only [width_pair, width_bit] <;> omega

theorem cons : Poly (fun p : A × List A => p.1 :: p.2) := by
  apply atom .cons 1
  intro p
  rw [width_cons, width_pair]
  omega

theorem append : Poly (fun p : List A × List A => p.1 ++ p.2) := by
  apply atom .append 0
  intro p
  have := width_append p.1 p.2
  rw [width_pair]
  omega

private theorem loop_bound {step : E × S × A → S} {t : E × S × A → Nat} {p : Polynomial Nat}
    (ht : ∀ x, t x + width (step x) ≤ p.eval (width x))
    (g : Polynomial Nat) (grow : ∀ e s a,
      width (step (e, s, a)) ≤ width s + g.eval (width e + width a))
    (e : E) (s : S) (xs : List A) (z n : Nat) (he : width e + width xs ≤ z)
    (h : width (e, s, xs) + xs.length * g.eval z ≤ n) :
    loopCost step t e s xs + width (loop step (e, s, xs)) ≤
      1 + 2 * n + xs.length * (1 + 2 * n + p.eval n) := by
  induction xs generalizing s with
  | nil =>
    simp only [width_pair, width_nil] at h
    simp [loopCost, loop]
    omega
  | cons a xs ih =>
    simp only [width_pair, width_cons, List.length_cons, Nat.succ_mul] at h he
    have hs := (grow e s a).trans
      (Nat.add_le_add_left (eval_mono g (by omega : width e + width a ≤ z)) _)
    have next := ih (step (e, s, a)) (by omega) (by simp only [width_pair]; omega)
    have cost := (ht (e, s, a)).trans (eval_mono p (show width (e, s, a) ≤ n by
      simp only [width_pair]; omega))
    simp only [loopCost, List.length_cons, Nat.succ_mul, width_pair, loop,
      List.foldl_cons] at next cost ⊢
    omega

theorem iterAdd {step : E × S × A → S} (body : Poly step) (g : Polynomial Nat)
    (grow : ∀ e s a, width (step (e, s, a)) ≤ width s + g.eval (width e + width a)) :
    Poly (loop step) := by
  obtain ⟨t, p, run, bound⟩ := body
  let cap := X + X * g
  refine ⟨_, 1 + 2 * cap + X * (1 + 2 * cap + p.comp cap), .iter run, ?_⟩
  rintro ⟨e, s, xs⟩
  simp only [cap, eval_add, eval_one, eval_mul, eval_ofNat, eval_X, eval_comp]
  have len : xs.length ≤ width (e, s, xs) := by
    simp only [width_pair]; have := length_le_width xs; omega
  refine (loop_bound bound g grow e s xs (width (e, s, xs)) _
    (by simp only [width_pair]; omega)
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ len) _)).trans ?_
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ len) _

theorem iter {step : E × S × A → S} (body : Poly step)
    (grow : ∀ e s a, width (step (e, s, a)) ≤ width s + width a + 1) :
    Poly (loop step) := by
  refine body.iterAdd (X + 1) (fun e s a => ?_)
  rw [eval_add, eval_X, eval_one]
  have := grow e s a
  omega

theorem flatMap {f : A → List B} (hf : Poly f) : Poly (List.flatMap f) := by
  let step (q : Bool × List B × A) := q.2.1 ++ f q.2.2
  have body : Poly step := append.comp ((fst.comp snd).pair (hf.comp (snd.comp snd)))
  obtain ⟨t, p, _, bound⟩ := hf
  have folded := body.iterAdd p (fun e s a => by
    change width (s ++ f a) ≤ _
    have := width_append s (f a)
    have := (bound a).trans (eval_mono p (Nat.le_add_left _ (width e)))
    omega)
  refine (folded.comp ((const false).pair ((const []).pair ident))).congr ?_
  intro xs
  exact List.flatMap_eq_foldl.symm

theorem on_words {f : Word → B} (hf : Poly f) :
    ∃ (t : Word → Nat) (p : Polynomial Nat), Runs f t ∧ ∀ w, t w ≤ p.eval w.length := by
  obtain ⟨t, p, run, bound⟩ := hf
  refine ⟨t, p.comp (2 * X + 1), run, fun w => ?_⟩
  have h := bound w
  rw [width_word] at h
  simp only [eval_comp, eval_add, eval_mul, eval_ofNat, eval_X, eval_one]
  omega

end Poly

end B0013.Bits
