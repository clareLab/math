module

public import B0179.Machine.Program

@[expose] public noncomputable section

namespace B0179.Program

open B0177

open Loop (Store)
open Function

def nodes : Program → List Program → Finset (List Program)
  | emit l, k => {emit l :: k}
  | inc i, k => {inc i :: k}
  | seq p q, k => insert (seq p q :: k) (p.nodes (q :: k) ∪ q.nodes k)
  | loop i p, k => insert (loop i p :: k) (p.nodes (loop i p :: k))

theorem mem_nodes (p : Program) (k : List Program) : p :: k ∈ p.nodes k := by
  cases p <;> simp [nodes]

variable (p : Program)

def states : Finset (Option (List Program)) :=
  insert none (insert (some []) ((p.nodes []).image some))

abbrev size := p.states.card

def encode (x : Option (List Program)) : Fin p.size :=
  p.states.equivFin (if h : x ∈ p.states then ⟨x, h⟩ else ⟨none, by simp [states]⟩)

def decode (q : Fin p.size) := (p.states.equivFin.symm q).val

theorem decode_encode {x : Option (List Program)} (hx : x ∈ p.states) :
    p.decode (p.encode x) = x := by simp [decode, encode, hx]

def timer := max 1 p.width

def index (i : ℕ) : Fin (p.timer + 1) := ⟨min i p.timer, by omega⟩

def test : Option (List Program) → Option (Fin (p.timer + 1))
  | none => none
  | some [] => some (Fin.last p.timer)
  | some (loop i _ :: _) => some (p.index i)
  | some _ => some (p.index 0)

def change (b : Fin 2) (j : ℕ) : Program → Shift
  | inc i => if j = i then .up else .stay
  | loop i _ => if j = i ∧ b = 1 then .down else .stay
  | _ => .stay

def next (b : Fin 2) (k : List Program) : Program → List Program
  | seq c d => c :: d :: k
  | loop i c => if b = 1 then c :: loop i c :: k else k
  | _ => k

def label : Program → Label
  | emit l => l
  | _ => .plain

def instruction (b : Fin 2) : Option (List Program) → Edge p.size (p.timer + 1)
  | none => ⟨p.encode none, fun _ => .stay, .plain⟩
  | some [] =>
    if b = 1 then
      ⟨p.encode (some []), fun j => if j = Fin.last p.timer then .down else .stay, .divide⟩
    else ⟨p.encode none, fun _ => .stay, .plain⟩
  | some (c :: k) =>
    ⟨p.encode (some (c.next b k)),
      fun j => if j.val = p.timer then .up else c.change b j.val, c.label⟩

def machine : Machine where
  states := p.size
  counters := p.timer + 1
  start := p.encode (some [p])
  final := p.encode none
  test q := p.test (p.decode q)
  edge q b := p.instruction b (p.decode q)

theorem wellFormed : p.machine.WellFormed := by
  intro q b j
  change Fin (p.timer + 1) at j
  change (p.instruction b (p.decode q)).shift j = Shift.down →
    p.test (p.decode q) = some j ∧ b = 1
  generalize p.decode q = z
  cases z with
  | none => simp [instruction]
  | some l =>
    cases l with
    | nil =>
      by_cases h : b = 1
      · simp only [instruction, h, ↓reduceIte, test]
        split
        · intro _; subst j; exact ⟨rfl, trivial⟩
        · simp
      · simp [instruction, h]
    | cons c k =>
      simp only [instruction]
      split
      · simp
      · cases c with
        | emit | seq => simp [change]
        | inc => simp only [change]; split <;> simp
        | loop i c =>
          simp only [change]
          split
          · next h =>
            intro _
            refine ⟨?_, h.2⟩
            rw [test, Option.some.injEq]
            apply Fin.ext
            simp only [index]
            omega
          · simp

def registers (s : Store) (t : ℕ) (j : Fin (p.timer + 1)) :=
  if j.val = p.timer then t else s j.val

theorem registers_index (s : Store) (t i : ℕ) (hi : i < p.timer) :
    p.registers s t (p.index i) = s i := by
  simp [registers, index, min_eq_left hi.le, hi.ne]

theorem registers_last (s : Store) (t : ℕ) :
    p.registers s t (Fin.last p.timer) = t := by simp [registers]

theorem registers_initial (m : ℕ) :
    p.registers (Counter.input m) 0 = p.machine.initial m := by
  funext j
  have hp : 0 < p.timer := by unfold timer; omega
  change (if j.val = p.timer then 0 else Counter.input m j.val) =
    if j.val = 0 then m else 0
  by_cases hj : j.val = 0
  · simp [hj, Counter.input, hp.ne]
  · simp [Counter.input, hj]

end B0179.Program
