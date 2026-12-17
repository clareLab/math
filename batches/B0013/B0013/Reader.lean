module

public import B0013.PolyLists

@[expose] public section

namespace B0013.Machine

open Bits Computability
open Statements (frame)

def hd (w : Word) := w.headD false
def more (w : Word) := !w.isEmpty

def proper (ds : Word) : Bool := !more ds || hd ds.reverse

private theorem proper_cons (b c : Bool) (ds : Word) :
    proper (b::c::ds) = proper (c::ds) := by
  simp only [proper, more, hd, List.reverse_cons]
  cases ds.reverse <;> simp

theorem proper_iff (ds : Word) : proper ds = true ↔ ∃ x, encodeNat x = ds := by
  have pos (d : Word) (ne : d ≠ []) :
      proper d = true ↔ ∃ x, encodePosNum x = d := by
    induction d with
    | nil => contradiction
    | cons b d ih =>
      cases d with
      | nil =>
        cases b with
        | false =>
          constructor
          · intro h; cases h
          · rintro ⟨x, h⟩
            cases x <;> simp [encodePosNum, encodePosNum_nonempty] at h
        | true => exact ⟨fun _ => ⟨.one, rfl⟩, fun _ => rfl⟩
      | cons c ds =>
        rw [proper_cons, ih (List.cons_ne_nil _ _)]
        constructor
        · rintro ⟨x, h⟩
          cases b
          · exact ⟨.bit0 x, congrArg (false :: ·) h⟩
          · exact ⟨.bit1 x, congrArg (true :: ·) h⟩
        · rintro ⟨x, h⟩
          cases x with
          | one => cases h
          | bit0 m | bit1 m => exact ⟨m, (List.cons.inj h).2⟩
  cases ds with
  | nil => exact ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩
  | cons b ds =>
    rw [pos (b :: ds) (List.cons_ne_nil _ _)]
    constructor
    · rintro ⟨x, h⟩
      exact ⟨x, by rw [encodeNat, PosNum.of_to_nat]; exact h⟩
    · rintro ⟨x, h⟩
      unfold encodeNat at h
      cases he : (x : Num) with
      | zero => rw [he] at h; cases h
      | pos m => rw [he] at h; exact ⟨m, h⟩

structure Reader where
  Q : Type
  [finite : Fintype Q]
  start : Q
  step : Q → Bool → Option Q

attribute [instance] Reader.finite

namespace Reader

def accepts (r : Reader) : Option r.Q → Word → Prop
  | q, [] => q = none
  | none, _ :: _ => False
  | some q, b :: w => accepts r (r.step q b) w

theorem done (r : Reader) (w : Word) : r.accepts none w ↔ w = [] := by
  cases w <;> simp [accepts]

def Recognizes {A : Type} (r : Reader) (put : A → Word) : Prop :=
  ∀ w, r.accepts (some r.start) w ↔ ∃ x, w = put x

def embed {A B : Type} (f : A → B) (exit : Option B) (s : Option A) :=
  s.elim exit (fun x => some (f x))

theorem split (r s : Reader) (f : r.Q → s.Q) (exit : Option s.Q)
    (link : ∀ q b, s.step (f q) b = embed f exit (r.step q b)) (q : Option r.Q) (w : Word) :
    s.accepts (embed f exit q) w ↔
      ∃ x y : Word, w = x ++ y ∧ r.accepts q x ∧ s.accepts exit y := by
  induction w generalizing q with
  | nil =>
    cases q <;> simp [accepts, embed]
  | cons b w ih =>
    cases q with
    | none => simp [embed, done]
    | some q =>
      change s.accepts (some (f q)) (b::w) ↔ _
      rw [accepts, link, ih]
      constructor
      · rintro ⟨x, y, rfl, hx, hy⟩
        exact ⟨b::x, y, rfl, hx, hy⟩
      · rintro ⟨_ | ⟨a, x⟩, y, h, hx, hy⟩
        · cases hx
        · obtain ⟨rfl, e⟩ := List.cons.inj h
          exact ⟨x, y, e, hx, hy⟩

def bit : Reader where
  Q := Unit
  start := ()
  step _ _ := none

theorem bit_ok : bit.Recognizes (fun b => [b]) := by
  intro w
  cases w with
  | nil => simp [accepts]
  | cons b w => exact (done bit w).trans (by simp)

def pair (r s : Reader) : Reader where
  Q := r.Q ⊕ s.Q
  start := .inl r.start
  step
    | .inl q, b => embed Sum.inl (some (.inr s.start)) (r.step q b)
    | .inr q, b => (s.step q b).map Sum.inr

variable {A B : Type} {r s : Reader} {put : A → Word} {put' : B → Word}

theorem pair_ok (hr : r.Recognizes put) (hs : s.Recognizes put') :
    (pair r s).Recognizes (fun p : A × B => put p.1 ++ put' p.2) := by
  have right (w : Word) :
      (pair r s).accepts (some (Sum.inr s.start)) w ↔ ∃ y, w = put' y := by
    refine (split s (pair r s) Sum.inr none ?_ (some s.start) w).trans ?_
    · intro q b
      change (s.step q b).map Sum.inr = _
      cases s.step q b <;> rfl
    · simp [done, hs _]
  intro w
  refine (split r (pair r s) Sum.inl (some (.inr s.start)) (fun _ _ => rfl)
    (some r.start) w).trans ?_
  constructor
  · rintro ⟨x, y, rfl, hx, hy⟩
    obtain ⟨a, rfl⟩ := (hr x).mp hx
    obtain ⟨b, rfl⟩ := (right y).mp hy
    exact ⟨(a, b), rfl⟩
  · rintro ⟨⟨a, b⟩, rfl⟩
    exact ⟨_, _, rfl, (hr _).mpr ⟨a, rfl⟩, (right _).mpr ⟨b, rfl⟩⟩

def seq (r : Reader) : Reader where
  Q := Option r.Q
  start := none
  step
    | none, false => none
    | none, true => some (some r.start)
    | some q, b => embed some (some none) (r.step q b)

theorem seq_ok (h : r.Recognizes put) : (seq r).Recognizes (frame put) := by
  intro w
  induction w using (measure (fun x : Word => x.length)).wf.induction with
  | h w ih =>
    simp only [InvImage, WellFoundedRelation.rel] at ih
    cases w with
    | nil =>
      constructor
      · intro he; cases he
      · rintro ⟨_ | ⟨x, xs⟩, he⟩ <;> cases he
    | cons b w =>
      cases b with
      | false =>
        change (seq r).accepts none w ↔ _
        rw [done]
        constructor
        · rintro rfl; exact ⟨[], rfl⟩
        · rintro ⟨_ | ⟨x, xs⟩, he⟩
          · exact (List.cons.inj he).2
          · cases he
      | true =>
        refine (split r (seq r) some (some none) (fun _ _ => rfl) (some r.start) w).trans ?_
        constructor
        · rintro ⟨x, y, e, hx, hy⟩
          obtain ⟨a, rfl⟩ := (h x).mp hx
          obtain ⟨xs, he⟩ := (ih y (by simp [e]; omega)).mp hy
          exact ⟨a::xs, by rw [frame, ← he, e]⟩
        · rintro ⟨_ | ⟨a, xs⟩, e⟩
          · cases e
          · have he : w = put a ++ frame put xs := (List.cons.inj e).2
            exact ⟨_, _, he, (h _).mpr ⟨a, rfl⟩, (ih _ (by simp [he]; omega)).mpr ⟨xs, rfl⟩⟩

def digits : Reader where
  Q := Option (Option Bool)
  start := some (some true)
  step
    | none, _ => some none
    | some none, b => some (some (some b))
    | some (some _), true => some (some none)
    | some (some true), false => none
    | some (some false), false => some none

def canonical (last : Bool) (ds : Word) : Bool :=
  if ds.isEmpty then last else proper ds

theorem canonical_cons (b c : Bool) (ds : Word) :
    canonical c (b::ds) = canonical b ds := by
  cases ds with
  | nil => simp [canonical, proper, more, hd]
  | cons a ds =>
    simp only [canonical, proper, more, hd, List.reverse_cons]
    cases ds.reverse <;> simp

theorem digits_spec (last : Bool) (w : Word) :
    digits.accepts (some (some (some last))) w ↔
      ∃ ds : Word, w = encode ds ∧ canonical last ds = true := by
  have dead (u : Word) : ¬ digits.accepts (some none) u := by
    induction u with
    | nil => intro h; cases h
    | cons _ _ ih => exact ih
  induction w using (measure (fun x : Word => x.length)).wf.induction generalizing last with
  | h w ih =>
    simp only [InvImage, WellFoundedRelation.rel] at ih
    cases w with
    | nil =>
      constructor
      · intro h; cases h
      · rintro ⟨_ | ⟨_, _⟩, he, _⟩ <;> cases he
    | cons b w =>
      cases b with
      | false =>
        constructor
        · intro h
          cases last with
          | false => exact (dead w h).elim
          | true =>
            have := (done digits w).mp h
            exact ⟨[], by rw [this]; rfl, rfl⟩
        · rintro ⟨_ | ⟨_, _⟩, he, h⟩
          · have hw : w = [] := (List.cons.inj he).2
            have hb : last = true := h
            subst w last
            rfl
          · cases he
      | true =>
        cases w with
        | nil =>
          constructor
          · intro h; cases h
          · rintro ⟨_ | ⟨_, _⟩, he, _⟩ <;> cases he
        | cons d w =>
          refine (ih w (by simp; omega) d).trans ?_
          constructor
          · rintro ⟨ds, rfl, h⟩
            exact ⟨d::ds, rfl, by rw [canonical_cons]; exact h⟩
          · rintro ⟨_ | ⟨e, ds⟩, he, h⟩
            · cases he
            · rw [enc_cons, enc_bit, List.singleton_append] at he
              obtain ⟨rfl, rfl⟩ := List.cons.inj (List.cons.inj he).2
              exact ⟨ds, rfl, by rwa [canonical_cons] at h⟩

theorem digits_ok : digits.Recognizes (Format.nat.put) := by
  intro w
  refine (digits_spec true w).trans ?_
  have eq (ds : Word) : canonical true ds = proper ds := by cases ds <;> rfl
  constructor
  · rintro ⟨ds, rfl, h⟩
    rw [eq, proper_iff] at h
    obtain ⟨x, rfl⟩ := h
    exact ⟨x, rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨Computability.encodeNat x, rfl, by rw [eq, proper_iff]; exact ⟨x, rfl⟩⟩

theorem exists_reader (s : Format A) : ∃ r : Reader, r.Recognizes s.put := by
  induction s with
  | bit => exact ⟨bit, bit_ok⟩
  | nat => exact ⟨digits, digits_ok⟩
  | pair _ _ hx hy =>
    obtain ⟨r, h⟩ := hx
    obtain ⟨s, k⟩ := hy
    exact ⟨_, pair_ok h k⟩
  | seq _ hx =>
    obtain ⟨r, h⟩ := hx
    exact ⟨_, seq_ok h⟩

end Reader

end B0013.Machine
