module

public import B0013.TapeClock

@[expose] public section

namespace B0013.SingleTape.Handoff

open Turing Function
open Statements (Model Halts Outputs)

theorem none_iterate {A : Type} (f : A → Option A) (n : Nat) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply]; exact ih

noncomputable section

variable {Γ Δ Q R : Type} [Inhabited Γ] [Inhabited Δ] [Inhabited Q] [Inhabited R]

def action (letter : PointedMap Γ Δ) (state : Q → R) :
    Q × TM0.Stmt Γ → R × TM0.Stmt Δ
  | (q, .move d) => (state q, .move d)
  | (q, .write a) => (state q, .write (letter a))

def liftCfg (letter : PointedMap Γ Δ) (state : Q → R) (c : TM0.Cfg Γ Q) :
    TM0.Cfg Δ R := ⟨state c.q, c.Tape.map letter⟩

theorem lift_run {p : TM0.Machine Γ Q} {q : TM0.Machine Δ R}
    (letter : PointedMap Γ Δ) (state : Q → R)
    (link : ∀ i a z, p i a = some z → q (state i) (letter a) = some (action letter state z))
    {x y : TM0.Cfg Γ Q} {k : Nat}
    (run : (flip bind (TM0.step p))^[k] (some x) = some y) :
    (flip bind (TM0.step q))^[k] (some (liftCfg letter state x)) =
      some (liftCfg letter state y) := by
  induction k generalizing x with
  | zero => rw [Option.some.inj run]; rfl
  | succ k ih =>
    rw [iterate_succ_apply] at run ⊢
    change (flip bind (TM0.step p))^[k] (TM0.step p x) = some y at run
    change (flip bind (TM0.step q))^[k] (TM0.step q (liftCfg letter state x)) = _
    cases h : TM0.step p x with
    | none => rw [h, none_iterate] at run; contradiction
    | some v =>
      rw [h] at run
      have step : TM0.step q (liftCfg letter state x) = some (liftCfg letter state v) := by
        obtain ⟨⟨j, s⟩, go, rfl⟩ := Option.map_eq_some_iff.mp h
        cases s <;> simp only [TM0.step, liftCfg, Tape.map_fst, link _ _ _ go,
          action, Option.map_some, Tape.map_move, Tape.map_write]
      rw [step]
      exact ih run

variable (m n : Model)

open Classical in
def mirror (a : m.Γ) : n.Γ :=
  if a = m.input false then n.input false else
  if a = m.input true then n.input true else default

theorem mirror_bit (b : Bool) : mirror m n (m.input b) = n.input b := by
  cases b <;> simp [mirror]

theorem mirror_blank : mirror m n default = default := by
  simp [mirror, (m.nonblank false).symm, (m.nonblank true).symm]

def left : PointedMap m.Γ (m.Γ × n.Γ) :=
  ⟨fun a => (a, mirror m n a), Prod.ext rfl (mirror_blank m n)⟩

def right : PointedMap n.Γ (m.Γ × n.Γ) :=
  ⟨fun a => (mirror n m a, a), Prod.ext (mirror_blank n m) rfl⟩

local instance (priority := high) startLeft {α β : Type} [Inhabited α] : Inhabited (α ⊕ β) :=
  ⟨.inl default⟩

def code : TM0.Machine (m.Γ × n.Γ) (m.Λ ⊕ n.Λ)
  | .inl i, h =>
    match m.table i h.1 with
    | none => some (.inr default, .write h)
    | some z => some (action (left m n) Sum.inl z)
  | .inr j, h => (n.table j h.2).map (action (right m n) Sum.inr)

def join : Model where
  Γ := m.Γ × n.Γ
  Λ := m.Λ ⊕ n.Λ
  input := ⟨fun b => (m.input b, n.input b), fun _ _ h => m.input.injective (congrArg Prod.fst h)⟩
  nonblank b h := m.nonblank b (congrArg Prod.fst h)
  table := code m n
  answer := Sum.elim (fun _ => false) n.answer

theorem start (w : Word) :
    liftCfg (left m n) Sum.inl (TM0.init (Λ := m.Λ) (w.map m.input)) =
      (TM0.init (Λ := m.Λ ⊕ n.Λ) (w.map (join m n).input)) := by
  simp only [liftCfg, TM0.init, Tape.map_mk₁, List.map_map]
  have changeLetter : (left m n).f ∘ m.input = (join m n).input := by
    funext b
    exact Prod.ext rfl (mirror_bit m n b)
  rw [changeLetter]
  rfl

theorem middle (w : Word) :
    (Tape.mk₁ (w.map m.input)).map (left m n) = (Tape.mk₁ (w.map n.input)).map (right m n) := by
  simp only [Tape.map_mk₁, List.map_map]
  have letters : (left m n).f ∘ m.input = (right m n).f ∘ n.input := by
    funext b
    exact Prod.ext (mirror_bit n m b).symm (mirror_bit m n b)
  rw [letters]

theorem compose {x y : Word} {b : Bool} {s t : Nat}
    (front : Outputs m x y s) (back : Halts n y b t) :
    Halts (join m n) x b (s+1+t) := by
  obtain ⟨i, hi, c, run, stop, tape⟩ := front
  obtain ⟨j, hj, d, done, halt, ans⟩ := back
  have first := lift_run (q := code m n) (left m n) Sum.inl (by
    intro l a z h
    simp only [code, show ∀ x, (left m n x).1 = x from fun _ => rfl, h]) run
  have last := lift_run (q := code m n) (right m n) Sum.inr (by
    intro l a z h
    change (n.table l a).map _ = _
    rw [h]; rfl) done
  have dead : m.table c.q c.Tape.head = none := Option.map_eq_none_iff.mp stop
  have final : n.table d.q d.Tape.head = none := Option.map_eq_none_iff.mp halt
  have hand : TM0.step (code m n) (liftCfg (left m n) Sum.inl c) =
      some (liftCfg (right m n) Sum.inr (TM0.init (Λ := n.Λ) (y.map n.input))) := by
    simp only [TM0.step, liftCfg, code, Tape.map_fst,
      show ∀ a, (left m n a).1 = a from fun _ => rfl,
      dead, Option.map_some, TM0.init]
    rw [← Tape.map_fst, Tape.write_self, tape, middle]
  refine ⟨j+(i+1), by omega, liftCfg (right m n) Sum.inr d, ?_, ?_, ans⟩
  · rw [start] at first
    change (flip bind (TM0.step (code m n)))^[j+(i+1)]
      (some (TM0.init (x.map (join m n).input))) = _
    rw [iterate_add_apply, iterate_succ_apply']
    erw [first]
    exact (congrArg ((flip bind (TM0.step (code m n)))^[j]) hand).trans last
  · change TM0.step (code m n) (liftCfg (right m n) Sum.inr d) = none
    simp only [TM0.step, liftCfg, code, Tape.map_fst,
      show ∀ a, (right m n a).2 = a from fun _ => rfl,
      final, Option.map_none]

end
end B0013.SingleTape.Handoff
