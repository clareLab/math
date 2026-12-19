module

public import B0013.PolyTime

@[expose] public section

namespace B0013.Bits.Poly

open Polynomial Computability

variable {A B : Type} [Binary A] [Binary B]

theorem join {f g : A → List B} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x ++ g x) := append.comp (hf.pair hg)

theorem prepend {f : A → B} {g : A → List B} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x :: g x) := cons.comp (hf.pair hg)

theorem tail : Poly (@List.tail A) := by
  apply atom .tail 0
  rintro (_ | ⟨x, xs⟩) <;> simp; omega

theorem rev : Poly (@List.reverse A) := by
  let step (q : Bool × List A × A) := q.2.2 :: q.2.1
  have body : Poly step := snd.second.prepend snd.first
  have h := body.iter (fun _ _ _ => by simp [step, Nat.add_comm])
  refine (h.comp ((const false).pair ((const []).pair ident))).congr ?_
  intro xs
  simp [loop, step]

theorem drop : Poly (fun p : List A × List B => p.2.drop p.1.length) := by
  let step (q : Bool × List B × A) := q.2.1.tail
  have body : Poly step := tail.comp snd.first
  have h := body.iter (fun _ s a => by cases s <;> simp [step]; omega)
  refine (h.comp ((const false).pair (snd.pair fst))).congr ?_
  rintro ⟨xs, ys⟩
  simp only [loop, step]
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih => simp [ih]

theorem take : Poly (fun p : List A × List B => p.2.take p.1.length) := by
  refine (rev.comp (drop.comp (drop.pair (rev.comp snd)))).congr ?_
  intro p
  simp [List.drop_reverse]; omega

theorem copies : Poly (fun p : Word × B => List.replicate p.1.length p.2) := by
  let step (q : B × List B × Bool) := q.1 :: q.2.1
  have body : Poly step := fst.prepend snd.first
  have h := body.iterAdd (X + 1) (fun _ _ _ => by simp [step]; omega)
  refine (h.comp (snd.pair ((const []).pair fst))).congr ?_
  rintro ⟨xs, b⟩
  simp [loop, step]

theorem times : Poly (fun p : Word × Word => List.replicate (p.1.length * p.2.length) false) := by
  have h := (flatten (A := Bool)).comp (copies (B := Word))
  refine ((copies (B := Bool)).comp (h.pair (const false))).congr ?_
  rintro ⟨x, y⟩
  simp [List.length_flatten, List.sum_replicate]

theorem fits : Poly (fun p : Word × Word => decide (p.1.length ≤ p.2.length)) := by
  refine ((drop.comp (snd.pair fst)).eq (const [])).congr ?_
  intro p
  simp [List.drop_eq_nil_iff]

def carry (p : Bool × Word) (b : Bool) : Bool × Word :=
  (p.1 && b, p.2 ++ [decide (p.1 ≠ b)])

def finish (p : Bool × Word) : Word := if p.1 then p.2 ++ [true] else p.2

private theorem increment (n : Nat) :
    finish ((encodeNat n).foldl carry (true, [])) = encodeNat (n+1) := by
  have off (xs ys : Word) : finish (xs.foldl carry (false, ys)) = ys ++ xs := by
    induction xs generalizing ys with
    | nil => simp [finish]
    | cons b xs ih =>
      rw [List.foldl_cons]
      cases b <;> simp [carry, ih]
  have pos (m : PosNum) (ys : Word) :
      finish ((encodePosNum m).foldl carry (true, ys)) = ys ++ encodePosNum m.succ := by
    induction m generalizing ys with
    | one => simp [encodePosNum, PosNum.succ, carry, finish]
    | bit0 m ih => simp [encodePosNum, PosNum.succ, carry, off]
    | bit1 m ih => simp [encodePosNum, PosNum.succ, carry, ih]
  rw [encodeNat, encodeNat, Nat.cast_succ, Num.add_one]
  cases (n : Num) with
  | zero => rfl
  | pos m => exact (pos m []).trans (List.nil_append _)

theorem succ : Poly Nat.succ := by
  have h : Poly (fun q : Bool × (Bool × Word) × Bool => carry q.2.1 q.2.2) := by
    have ne := (snd.first.first.eq (A := Bool × (Bool × Word) × Bool) snd.second).neg
    refine ((snd.first.first.and snd.second).pair
      (snd.first.second.join ne.singleton)).congr ?_
    intro q
    simp [carry]
  have hc := h.iter (fun _ s b => by
    have he := width_append s.2 [decide (s.1 ≠ b)]
    simp only [carry, width_pair, width_bit]
    rw [width_word, width_word]
    simp; omega)
  have digits : Poly encodeNat := by
    refine (ident.parsed ([] : Word) [] |>.comp (pack (A := Nat))).congr ?_
    intro x
    change ((decode (encode (encodeNat x))).map id).getD [] = _
    simp
  have hf : Poly finish := fst.ite (snd.join (const [true])) snd
  have plus : Poly (fun n => encodeNat (n+1)) := by
    refine (hf.comp (hc.comp ((const false).pair ((const (true, [])).pair digits)))).congr ?_
    intro x
    exact increment x
  refine ((ident.parsed (0 : Nat) 0).comp (pack.comp plus)).congr ?_
  intro n
  change ((decode (encode (n+1))).map id).getD 0 = _
  simp

theorem length : Poly (@List.length A) := by
  have body : Poly (fun p : Bool × Nat × A => p.2.1.succ) := succ.comp snd.first
  have hp := body.iterAdd (C 2) (fun _ s _ => by
    simp only [eval_C, width_nat]
    have h := Nat.lt_size_self s
    have hs : s.succ.size ≤ s.size + 1 := Nat.size_le.mpr (by rw [Nat.pow_succ]; omega)
    omega)
  refine (hp.comp ((const false).pair ((const 0).pair ident))).congr ?_
  intro xs
  simp [loop, Nat.succ_eq_add_one]

theorem head {X : Type} [Binary X] (d : X) : Poly (fun xs : List X => xs.headD d) := by
  let step (q : Bool × X × X) := q.2.2
  have body : Poly step := snd.second
  have h := body.iter (fun _ s x => by change width x ≤ _; omega)
  refine (h.comp ((const false).pair ((const d).pair rev))).congr ?_
  intro xs
  cases xs <;> simp [loop, step]

end B0013.Bits.Poly

namespace B0013.Bits

variable {A B : Type} [Binary A] [Binary B]

theorem enc_pair (x : A) (y : B) : encode (x, y) = encode x ++ encode y := rfl

theorem enc_cons (x : A) (xs : List A) : encode (x :: xs) = true :: (encode x ++ encode xs) :=
  rfl

theorem enc_bit (b : Bool) : encode b = [b] := rfl

def strip (x y : Word) := (x.reverse.drop y.length).reverse

theorem strip_append (x y : Word) : strip (x ++ y) y = x := by simp [strip]

theorem enc_append (xs ys : List A) :
    encode (xs ++ ys) = strip (encode xs) [false] ++ encode ys := by
  have aux (zs : List A) : ∃ t : Word, encode zs = t ++ [false] ∧
      encode (zs ++ ys) = t ++ encode ys := by
    induction zs with
    | nil => exact ⟨[], rfl, rfl⟩
    | cons z zs ih =>
      obtain ⟨t, ht, he⟩ := ih
      exact ⟨true :: (encode z ++ t), by simp [enc_cons, ht, he]⟩
  obtain ⟨_, ht, he⟩ := aux xs
  rw [ht, strip_append, he]

theorem output_le {f : A → B} {t : A → Nat} (h : Runs f t) (x : A) : width (f x) ≤ t x := by
  induction h with
  | atom => exact Nat.le_add_left _ _
  | comp _ _ _ hg => exact (hg _).trans (Nat.le_add_left _ _)
  | pair _ _ hf hg =>
    rw [width_pair]
    exact Nat.add_le_add ((hf x).trans (Nat.le_add_left _ _)) (hg x)
  | @iter E S A _ _ _ step t _ _ =>
    rcases x with ⟨e, s, xs⟩
    change width (xs.foldl (fun u a => step (e, u, a)) s) ≤ loopCost step t e s xs
    induction xs generalizing s with
    | nil => exact Nat.le_add_left _ _
    | cons a xs ih => exact (ih _).trans (Nat.le_add_left _ _)

end B0013.Bits
