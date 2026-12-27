module

public import B0151.Group.Simulation
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.Computability.Primrec.List

@[expose] public section

namespace B0151

section Homomorphisms

variable {G H : Type*} [Group G] [Group H] (φ : G →* H) {K : ℕ}

theorem map_conjugate (x g : G) : φ (conjugate x g) = conjugate (φ x) (φ g) := by
  simp only [conjugate, map_mul, map_inv]

theorem map_conjugateWord (w : List (G × Bool)) (f : G) :
    φ (conjugateWord w f) = conjugateWord (w.map fun p => (φ p.1, p.2)) (φ f) := by
  induction w with
  | nil => exact map_one φ
  | cons p w ih =>
    rw [conjugateWord_cons, map_mul, ih, List.map_cons, conjugateWord_cons]
    rcases p with ⟨g, _ | _⟩
    · simp only [Bool.false_eq_true, ite_false, map_inv, map_conjugate]
    · simp only [ite_true, map_conjugate]

theorem map_composeList {ι : Type*} {ψ : ι → G → G} {ψ' : ι → H → H}
    (h : ∀ n f, φ (ψ n f) = ψ' n (φ f)) (l : List ι) (f : G) :
    φ (composeList ψ l f) = composeList ψ' l (φ f) := by
  induction l with
  | nil => rfl
  | cons n l ih => rw [composeList_cons, composeList_cons, h, ih]

theorem map_starOp (a b : Fin K → G) (n : Fin K) (f : G) :
    φ (starOp a b n f) = starOp (fun m => φ (a m)) (fun m => φ (b m)) n (φ f) := by
  rw [starOp, starOp, map_conjugateWord]
  simp only [starWord, List.map_cons, List.map_nil, map_one, map_inv]

theorem map_flagOp (A : Fin (K + 1) → G) (n : Fin K) (f : G) :
    φ (flagOp A n f) = flagOp (fun e => φ (A e)) n (φ f) := by
  rw [flagOp, flagOp, map_conjugateWord]
  simp only [flagWord, List.map_cons, List.map_nil, map_one]

theorem map_configElement (x : ℕ → Finset (Fin (K + 1)) → G) (a b : Fin K → G)
    (A : Fin (K + 1) → G) (κ : CounterConfig K) :
    φ (configElement x a b A κ) = configElement (fun i β => φ (x i β)) (fun m => φ (a m))
      (fun m => φ (b m)) (fun e => φ (A e)) κ := by
  rw [configElement, configElement, map_composeList φ (fun n f => map_flagOp φ A n f),
    map_composeList φ (fun n f => map_starOp φ a b n f)]

theorem map_zpowProd (a : Fin K → G) (v : Fin K → ℤ) :
    φ (zpowProd a v) = zpowProd (fun m => φ (a m)) v := by
  simp only [zpowProd, map_list_prod, List.map_map, Function.comp_def, map_zpow]

end Homomorphisms

section Words

variable {α : Type*}

def conjugateList (w g : List (α × Bool)) : List (α × Bool) := FreeGroup.invRev g ++ w ++ g

def conjugateWordList (u : List (List (α × Bool) × Bool)) (w : List (α × Bool)) :
    List (α × Bool) :=
  (u.map fun p => if p.2 then conjugateList w p.1
    else FreeGroup.invRev (conjugateList w p.1)).flatten

theorem mk_conjugateList (w g : List (α × Bool)) :
    FreeGroup.mk (conjugateList w g) = conjugate (FreeGroup.mk w) (FreeGroup.mk g) := by
  rw [conjugateList, conjugate, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk]

theorem mk_conjugateWordList (u : List (List (α × Bool) × Bool)) (w : List (α × Bool)) :
    FreeGroup.mk (conjugateWordList u w) =
      conjugateWord (u.map fun p => (FreeGroup.mk p.1, p.2)) (FreeGroup.mk w) := by
  induction u with
  | nil => rfl
  | cons p u ih =>
    show FreeGroup.mk ((if p.2 then conjugateList w p.1
      else FreeGroup.invRev (conjugateList w p.1)) ++ conjugateWordList u w) = _
    rw [← FreeGroup.mul_mk, ih, List.map_cons, conjugateWord_cons]
    rcases p with ⟨g, _ | _⟩
    · simp only [Bool.false_eq_true, ite_false, ← FreeGroup.inv_mk, mk_conjugateList]
    · simp only [ite_true, mk_conjugateList]

theorem primrec_listInvRev [Primcodable α] :
    Primrec (FreeGroup.invRev : List (α × Bool) → List (α × Bool)) :=
  (Primrec.list_reverse.comp (Primrec.list_map (f := id) (g := fun _ z => (z.1, !z.2))
    Primrec.id (Primrec.pair (Primrec.fst.comp Primrec.snd)
      (Primrec.not.comp (Primrec.snd.comp Primrec.snd))))).of_eq fun _ => rfl

theorem primrec_conjugateList [Primcodable α] (g : List (α × Bool)) :
    Primrec fun w : List (α × Bool) => conjugateList w g :=
  Primrec.list_append.comp (Primrec.list_append.comp (Primrec.const _) Primrec.id)
    (Primrec.const _)

theorem primrec_conjugateWordList [Primcodable α] (u : List (List (α × Bool) × Bool)) :
    Primrec fun w : List (α × Bool) => conjugateWordList u w := by
  induction u with
  | nil => exact Primrec.const []
  | cons p u ih =>
    have hp : Primrec fun w : List (α × Bool) =>
        if p.2 then conjugateList w p.1 else FreeGroup.invRev (conjugateList w p.1) := by
      rcases p with ⟨g, _ | _⟩
      · exact (primrec_listInvRev.comp (primrec_conjugateList g)).of_eq fun w => by simp
      · exact (primrec_conjugateList g).of_eq fun w => by simp
    exact (Primrec.list_append.comp hp ih).of_eq fun w => rfl

end Words

end B0151
