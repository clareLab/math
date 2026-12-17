module

public import B0013.Columns

@[expose] public section

namespace B0013.SingleTape

open Turing Machine.Stack Function
open Statements (Model)

inductive Label (p : Block)
  | main (l : Option p.Label)
  | right (l : Option p.Label) (q : Queue (delay p))
  | scan (l : Option p.Label) (q : Queue (delay p))
  | back (l : Option p.Label)
  | halt (b : Bool)

variable (p : Block)

instance : Inhabited (Label p) := ⟨.main (some p.start)⟩

noncomputable instance : Fintype (Label p) := by
  let f : Option p.Label ⊕ Option p.Label ⊕ Bool ⊕
      (Bool × Option p.Label × Queue (delay p)) → Label p
    | .inl l => .main l
    | .inr (.inl l) => .back l
    | .inr (.inr (.inl b)) => .halt b
    | .inr (.inr (.inr (false, l, q))) => .right l q
    | .inr (.inr (.inr (true, l, q))) => .scan l q
  have sur : Surjective f := by
    intro l
    cases l with
    | main i => exact ⟨.inl i, rfl⟩
    | right i q => exact ⟨.inr (.inr (.inr (false, i, q))), rfl⟩
    | scan i q => exact ⟨.inr (.inr (.inr (true, i, q))), rfl⟩
    | back i => exact ⟨.inr (.inl i), rfl⟩
    | halt b => exact ⟨.inr (.inr (.inl b)), rfl⟩
  let _ : Fintype (Queue (delay p)) := Fintype.ofFinite _
  let _ := Finite.of_surjective f sur
  exact Fintype.ofFinite _

noncomputable def code : Label p → Tops → Option (Label p × TM0.Stmt Tops)
  | .main (some l), h => some (.right (p.code l h).2 (initial p l h), .write blank)
  | .main none, h => some (.halt (h.1.getD false), .write h)
  | .right l q, _ => some (.scan l q, .move .right)
  | .scan l q, h =>
    if emit q h = blank then some (.back l, .move .left)
    else some (.right l (advance q h), .write (emit q h))
  | .back l, h =>
    if h = blank then some (.main l, .move .right) else some (.back l, .move .left)
  | .halt _, _ => none

noncomputable def model : Model where
  Γ := Tops
  Λ := Label p
  input := ⟨letter, fun _ _ h => Option.some.inj (congrArg Prod.fst h)⟩
  nonblank b := by intro h; cases h
  table := code p
  answer
    | .halt b => b
    | _ => false

def Walk (l : Label p) (t : Tape Tops) (r : Label p) (u : Tape Tops) (n : Nat) : Prop :=
  (flip bind (TM0.step (code p)))^[n] (some ⟨l, t⟩) = some ⟨r, u⟩

variable {p} {l r j : Label p} {t u v : Tape Tops} {n m : Nat}

theorem Walk.then (h : Walk p l t r u n) (k : Walk p r u j v m) :
    Walk p l t j v (m+n) := by
  unfold Walk at *
  rw [iterate_add_apply, h, k]

theorem write {b : Tops} (e : code p l t.head = some (r, .write b)) :
    Walk p l t r (t.write b) 1 := by
  change TM0.step (code p) ⟨l, t⟩ = _
  simp only [TM0.step, e, Option.map_some]

theorem move (d : Dir) (e : code p l t.head = some (r, .move d)) :
    Walk p l t r (t.move d) 1 := by
  change TM0.step (code p) ⟨l, t⟩ = _
  simp only [TM0.step, e, Option.map_some]

variable (p) (next : Option p.Label)

theorem rewind (left right : List Tops) (h : ∀ b ∈ left, b ≠ blank) :
    Walk p (.back next) ((Tape.mk₂ left right).move .left)
      (.main next) (Tape.mk₁ (left.reverse ++ right)) (left.length + 1) := by
  induction left generalizing right with
  | nil =>
    have step : Walk p (.back next) ((Tape.mk₂ [] right).move .left)
        (.main next) (((Tape.mk₂ [] right).move .left).move .right) 1 :=
      move _ (by rw [code, ite_eq_left (by rfl)])
    rw [Tape.move_left_right] at step
    exact step
  | cons b left ih =>
    have eq : (Tape.mk₂ (b::left) right).move .left = Tape.mk₂ left (b::right) := by
      simp [Tape.mk₂]
    rw [eq, List.reverse_cons, List.append_assoc, List.singleton_append]
    refine (move (p := p) (l := .back next) .left ?_).then
      (ih (b::right) (fun c hc => h c (.tail _ hc)))
    rw [code, ite_eq_right (show (Tape.mk₂ left (b::right)).head ≠ blank from h b (.head _))]

private theorem next_cell (a : Tops) (l r : List Tops) :
    ((Tape.mk₂ l r).write a).move .right = Tape.mk₂ (a::l) r.tail := by
  simp [Tape.mk₂]

theorem scan (q : Queue (delay p)) (s : State) (left : List Tops) :
    let out := add q.val s
    Walk p (.scan next q) (Tape.mk₂ left (cols s))
      (.back next) ((Tape.mk₂ ((cols out).reverse ++ left) []).move .left)
      (2 * height out + 1) := by
  intro out
  have lemma' (i : Nat) (q : Queue (delay p)) (s : State) (left : List Tops)
      (hi : height (add q.val s) = i) :
      Walk p (.scan next q) (Tape.mk₂ left (cols s))
        (.back next) ((Tape.mk₂ ((cols (add q.val s)).reverse ++ left) []).move .left)
        (2 * i + 1) := by
    induction i generalizing q s left with
    | zero =>
      have small : height s = 0 := by
        simp only [height, add, List.length_append] at hi
        unfold height
        omega
      have empty : heads (add q.val s) = blank := by
        have := col_empty (add q.val s) (i := 0) hi.le
        simpa [column, heads, List.head?_eq_getElem?] using this
      have e : emit q (Tape.mk₂ left (cols s)).head = blank := by
        change emit q (cols s).headI = _
        rw [cols_head, emit, head_add, empty]
      have h := move (p := p) (l := .scan next q) (r := .back next)
        (t := Tape.mk₂ left (cols s)) .left (by rw [code, ite_eq_left e])
      simpa only [cols, hi, small, List.range_zero, List.map_nil, List.reverse_nil, List.nil_append]
        using h
    | succ i ih =>
      let y := heads (add q.val s)
      let q' := advance q (heads s)
      have ne : y ≠ blank := by
        simpa [y, column, heads, List.head?_eq_getElem?] using
          col_nonblank (s := add q.val s) (i := 0) (by omega)
      have e : code p (.scan next q) (Tape.mk₂ left (cols s)).head =
          some (.right next q', .write y) := by
        change code p (.scan next q) (cols s).headI = _
        rw [cols_head, code, emit, head_add, ite_eq_right ne]
      have h := (write (t := Tape.mk₂ left (cols s)) e).then
        (move (r := .scan next q') .right rfl)
      rw [next_cell, cols_tail] at h
      have eq : add q'.val (tails s) = tails (add q.val s) := tail_add _ _
      have tail := ih q' (tails s) (y::left) (by rw [eq, height_tail, hi]; rfl)
      rw [eq] at tail
      rw [cols_cons (add q.val s) (by omega), List.reverse_cons, List.append_assoc,
        List.singleton_append,
        show 2*(i+1)+1 = (2*i+1)+(1+1) by omega]
      exact h.then tail
  exact lemma' _ q s left rfl

theorem sweep (q : Queue (delay p)) (s : State) :
    let out := add q.val s
    Walk p (.scan next q) (Tape.mk₁ (cols s)) (.main next)
      (Tape.mk₁ (cols out)) (3 * height out + 2) := by
  intro out
  have a := scan p next q s []
  dsimp only at a
  rw [List.append_nil] at a
  have b := rewind p next (cols out).reverse [] (by
    intro x hx
    rw [List.mem_reverse] at hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact col_nonblank (List.mem_range.mp hi))
  rw [List.reverse_reverse, List.append_nil, List.length_reverse, length_cols] at b
  rw [show 3 * height out + 2 = height out + 1 + (2 * height out + 1) by omega]
  exact a.then b

theorem clear_origin (s : State) :
    ((Tape.mk₁ (cols s)).write blank).move .right = Tape.mk₁ (cols (tails s)) := by
  have empty : ListBlank.mk [blank] = ListBlank.mk ([] : List Tops) :=
    ListBlank.cons_head_tail (ListBlank.mk ([] : List Tops))
  rw [Tape.mk₁, next_cell, cols_tail, Tape.mk₁, Tape.mk₂, Tape.mk₂, empty]

theorem one_edge (l : p.Label) (s : State) :
    let instr := p.code l (heads s)
    let out := act instr.1 s
    Walk p (.main (some l)) (Tape.mk₁ (cols s)) (.main instr.2)
      (Tape.mk₁ (cols out)) (3 * height out + 4) := by
  intro instr out
  let q := initial p l (heads s)
  have e : code p (.main (some l)) (Tape.mk₁ (cols s)).head =
      some (.right instr.2 q, .write blank) := by
    change code p (.main (some l)) (cols s).headI = _
    rw [cols_head]
    rfl
  have first := (write (t := Tape.mk₁ (cols s)) e).then (move (r := .scan instr.2 q) .right rfl)
  rw [clear_origin] at first
  have rest := sweep p instr.2 q (tails s)
  dsimp only at rest
  have eq : add q.val (tails s) = out := act_add _ _
  rw [eq] at rest
  exact first.then rest

theorem path_time {l s t n} (h : Path p l s t n) :
    ∃ k ≤ n * (3 * (height s + n * delay p) + 4),
      Walk p (.main l) (Tape.mk₁ (cols s)) (.main none) (Tape.mk₁ (cols t)) k := by
  induction h with
  | done => exact ⟨0, Nat.zero_le _, rfl⟩
  | @step l s op next t n he _ ih =>
    obtain ⟨k, hk, h⟩ := ih
    have e := one_edge p l s
    have inc := act_size p l s
    rw [he] at e inc
    dsimp only at e inc
    refine ⟨_, ?_, e.then h⟩
    rw [Nat.succ_mul n (delay p), Nat.succ_mul n]
    exact Nat.add_le_add (hk.trans (Nat.mul_le_mul_left _ (by omega))) (by omega)

end B0013.SingleTape
