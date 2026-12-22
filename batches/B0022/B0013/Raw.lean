module

public import B0013.Radii
public import B0013.Binary

@[expose] public section

namespace B0013.Raw
open Statements Finset

abbrev QuantTag := Bool × Bool

def mark (l : List QuantTag) (c : QuantTag) := tagged l c

def headPair (l : List QuantTag) : Block := (mark l (false, false), mark l (false, true))
def tailPair (l : List QuantTag) : Block := (mark l (true, false), mark l (true, true))

def legal (d : Nat) (p : Instance) : Bool :=
  p.2.all fun c => decide (c.length ≤ d) && c.all (fun l => decide (l.1 < p.1.length))

theorem well_formed {p : Instance} {d : Nat} :
    legal d p = true ↔ Width p.2 d ∧ Indexed p.2 p.1.length := by
  simp only [legal, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, Width, Indexed]
  exact ⟨fun h => ⟨fun c hc => (h c hc).1, fun c hc => (h c hc).2⟩,
    fun ⟨a, b⟩ c hc => ⟨a c hc, b c hc⟩⟩

theorem legal_iff {p : Instance} {d : Nat} : legal d p = true ↔ Legal d p := by
  simp only [legal, Legal, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq]

theorem member {l : List QuantTag} {i : Nat} {c : QuantTag} :
    i ∈ mark l c ↔ l[i]? = some c := by
  rw [mark, tagged, mem_filter, mem_range]
  exact and_iff_right_of_imp fun h => (List.getElem?_eq_some_iff.mp h).choose

def existCount (p : Instance) := (headPair p.1).2.card + (tailPair p.1).2.card

def TrueAt (d : Nat) (p : Instance) :=
  legal d p = true ∧ Four p.2 (headPair p.1) (tailPair p.1) (fun _ => false)

def Language (d : Nat) (w : Word) : Prop :=
  ∃ p : Instance, Bits.encode p = w ∧ TrueAt d p

theorem bit_length (p : Instance) :
    Bits.width p = 3*p.1.length + 1 + Bits.width p.2 := by
  rw [Bits.width_pair]
  congr 1
  generalize p.1 = l
  induction l with
  | nil => rfl
  | cons a xs ih => simp only [Bits.width_cons, Bits.width_pair, Bits.width_bit,
      List.length_cons, ih]; omega

theorem encode_eq (p : Instance) : Bits.encode p = instanceWord p := rfl

theorem language_iff (d : Nat) (w : Word) : Language d w ↔ Accepts d w := by
  refine exists_congr fun p => ?_
  rw [encode_eq, TrueAt, legal_iff]
  rfl

end B0013.Raw
