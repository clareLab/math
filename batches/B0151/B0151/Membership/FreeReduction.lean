module

public import Mathlib.Computability.Primrec.List
public import Mathlib.GroupTheory.FreeGroup.Reduce

@[expose] public section

namespace B0151

def reductionStep (z : ℕ × Bool) (L : List (ℕ × Bool)) : List (ℕ × Bool) :=
  List.casesOn L [z] fun w t => if z.1 = w.1 ∧ z.2 = !w.2 then t else z :: w :: t

theorem reduce_eq_foldr (L : List (ℕ × Bool)) :
    FreeGroup.reduce L = L.foldr reductionStep [] := by
  induction L with
  | nil => rfl
  | cons z L ih =>
    rw [List.foldr_cons, ← ih, FreeGroup.reduce.cons]
    rfl

theorem primrec_reductionStep : Primrec₂ reductionStep := by
  have hc : PrimrecPred fun p : ((ℕ × Bool) × List (ℕ × Bool)) × ((ℕ × Bool) × List (ℕ × Bool)) =>
      p.1.1.1 = p.2.1.1 ∧ p.1.1.2 = !p.2.1.2 :=
    (Primrec.eq.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))).and
    (Primrec.eq.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.not.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))))
  have hh := Primrec.ite hc (Primrec.snd.comp Primrec.snd)
    (Primrec.list_cons.comp (Primrec.fst.comp Primrec.fst)
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)))
  refine (Primrec.list_casesOn (f := fun p : (ℕ × Bool) × List (ℕ × Bool) => p.2)
    (g := fun p => [p.1])
    (h := fun p q => if p.1.1 = q.1.1 ∧ p.1.2 = !q.1.2 then q.2 else p.1 :: q.1 :: q.2)
    Primrec.snd (Primrec.list_cons.comp Primrec.fst (Primrec.const [])) hh).of_eq ?_
  rintro ⟨z, _ | ⟨w, t⟩⟩ <;> rfl

theorem primrec_reduce : Primrec (FreeGroup.reduce : List (ℕ × Bool) → List (ℕ × Bool)) :=
  (Primrec.list_foldr (f := id) (g := fun _ => []) (h := fun _ p => reductionStep p.1 p.2)
    Primrec.id (Primrec.const [])
    (primrec_reductionStep.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd))).of_eq fun L => (reduce_eq_foldr L).symm

theorem primrec_invRev : Primrec (FreeGroup.invRev : List (ℕ × Bool) → List (ℕ × Bool)) :=
  (Primrec.list_reverse.comp (Primrec.list_map (f := id) (g := fun _ z => (z.1, !z.2))
    Primrec.id (Primrec.pair (Primrec.fst.comp Primrec.snd)
      (Primrec.not.comp (Primrec.snd.comp Primrec.snd))))).of_eq fun _ => rfl

end B0151
