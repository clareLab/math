module

public import B0013.PolyLists

@[expose] public section

namespace B0013.Machine.Stack

abbrev Stacks (A : Type) := A × A × A × A
abbrev State := Stacks Word
abbrev Tops := Stacks (Option Bool)
abbrev Edit := Bool × Word
abbrev Action := Stacks Edit

def heads (s : State) : Tops := (s.1.head?, s.2.1.head?, s.2.2.1.head?, s.2.2.2.head?)

def edit (e : Edit) (w : Word) : Word := e.2 ++ if e.1 then w.tail else w
def act (op : Action) (s : State) : State :=
  (edit op.1 s.1, edit op.2.1 s.2.1, edit op.2.2.1 s.2.2.1, edit op.2.2.2 s.2.2.2)

abbrev stay : Edit := (false, [])
abbrev pop : Edit := (true, [])
abbrev push (w : Word) : Edit := (false, w)
abbrev hold : Action := (stay, stay, stay, stay)

structure Block where
  Label : Type
  [finite : Fintype Label]
  start : Label
  code : Label → Tops → Action × Option Label

attribute [instance] Block.finite

inductive Path (p : Block) : Option p.Label → State → State → Nat → Prop
  | done {s n} : Path p none s s n
  | step {l s op next t n} (eval : p.code l (heads s) = (op, next))
      (rest : Path p next (act op s) t n) : Path p (some l) s t (n+1)

abbrev Runs (p : Block) := Path p (some p.start)

variable {p q : Block} {s t u : State} {n m : Nat}

theorem Path.mono {l : Option p.Label} (h : Path p l s t n) (le : n ≤ m) : Path p l s t m := by
  induction h generalizing m with
  | done => exact .done
  | step step _ ih =>
    cases m with
    | zero => omega
    | succ m => exact .step step (ih (by omega))

def jump {A B : Type} (f : A → B) (exit : Option B) (l : Option A) : Option B :=
  l.elim exit (fun a => some (f a))

def rename {A B : Type} (f : A → B) (exit : Option B) (cmd : Action × Option A) :=
  (cmd.1, jump f exit cmd.2)

theorem Path.link {l : Option p.Label} (h : Path p l s t n)
    (f : p.Label → q.Label) (exit : Option q.Label)
    (code : ∀ i x, q.code (f i) x = rename f exit (p.code i x))
    (rest : Path q exit t u m) : Path q (jump f exit l) s u (n+m) := by
  induction h with
  | done => exact rest.mono (Nat.le_add_left _ _)
  | step e _ ih =>
    rw [Nat.succ_add]
    exact .step ((code ..).trans (congrArg (rename f exit) e)) (ih rest)

def atom (op : Tops → Action) : Block where
  Label := Unit
  start := ()
  code _ x := (op x, none)

def seq (p q : Block) : Block where
  Label := p.Label ⊕ q.Label
  start := .inl p.start
  code
    | .inl l, x => rename Sum.inl (some (.inr q.start)) (p.code l x)
    | .inr l, x => rename Sum.inr none (q.code l x)

theorem then_run (a : Runs p s t n) (b : Runs q t u m) : Runs (seq p q) s u (n+m) := by
  have endq := b.link (q := seq p q) Sum.inr none (fun _ _ => rfl) (m := 0) .done
  exact a.link (q := seq p q) Sum.inl (some (Sum.inr q.start)) (fun _ _ => rfl) endq

def branch (test : Tops → Bool) (p q : Block) : Block where
  Label := Option (p.Label ⊕ q.Label)
  start := none
  code
    | none, x => (hold, some (some (if test x then .inl p.start else .inr q.start)))
    | some (.inl l), x => rename (some ∘ Sum.inl) none (p.code l x)
    | some (.inr l), x => rename (some ∘ Sum.inr) none (q.code l x)

variable {test : Tops → Bool}

theorem yes (h : test (heads s) = true) (a : Runs p s t n) :
    Runs (branch test p q) s t (n+1) := by
  have r := a.link (q := branch test p q) (some ∘ Sum.inl) none (fun _ _ => rfl) (m := 0) .done
  exact Path.step (p := branch test p q) (op := hold) (next := some (some (Sum.inl p.start)))
    (by simp [branch, h]) r

theorem no (h : test (heads s) = false) (a : Runs q s t n) :
    Runs (branch test p q) s t (n+1) := by
  have r := a.link (q := branch test p q) (some ∘ Sum.inr) none (fun _ _ => rfl) (m := 0) .done
  exact Path.step (p := branch test p q) (op := hold) (next := some (some (Sum.inr q.start)))
    (by simp [branch, h]) r

def repeatWhile (test : Tops → Bool) (p : Block) : Block where
  Label := Option p.Label
  start := none
  code
    | none, x => (hold, if test x then some (some p.start) else none)
    | some l, x => rename some (some none) (p.code l x)

theorem stop (h : test (heads s) = false) : Runs (repeatWhile test p) s s 1 :=
  .step (op := hold) (next := none) (by simp [repeatWhile, h]) .done

theorem again (h : test (heads s) = true) (a : Runs p s t n)
    (b : Runs (repeatWhile test p) t u m) : Runs (repeatWhile test p) s u (n+m+1) := by
  have r := a.link (q := repeatWhile test p) some (some none) (fun _ _ => rfl) b
  exact Path.step (p := repeatWhile test p) (op := hold) (next := some (some p.start))
    (by simp [repeatWhile, h]) r

abbrev blank : Tops := (none, none, none, none)

end B0013.Machine.Stack
