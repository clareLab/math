module

public import B0013.UniformOn
public import B0013.WideIndex
public import B0013.PolyLists

@[expose] public section

namespace B0013.Wide.Uniform
open Statements Finset

open B0013.Bits

open Numbered

variable {I A B : Type} [Binary A] [Binary B] {e : I → A}
  {F : I → Type} [∀ i, Numbered (F i)]

def child (e : I → A) (F : I → Type) [∀ i, Numbered (F i)] (p : Sigma F) :=
  (e p.1, unary (tag p.2))

theorem On.down {f : I → B} (h : On e f) (F : I → Type) [∀ i, Numbered (F i)] :
    On (child e F) (fun p => f p.1) :=
  On.usingEnv (j := Sigma.fst) h ⟨_, Poly.fst, fun _ => rfl⟩

theorem Small.down {f : I → Nat} (h : Small e f) (F : I → Type) [∀ i, Numbered (F i)] :
    Small (child e F) (fun p => f p.1) :=
  On.down h F

theorem counter (e : I → A) (F : I → Type) [∀ i, Numbered (F i)] :
    Small (child e F) (fun p => tag p.2) :=
  (On.input (child e F)).map Poly.snd

private theorem vals (n) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem <;> simp

theorem On.loop {f : (i : I) → F i → List B} (len : Small e (fun i => size (F i)))
    (body : On (child e F) (fun x => f x.1 x.2)) :
    On e (fun i => (entries (F i)).flatMap (f i)) := by
  obtain ⟨step, fast, spec⟩ := body
  have work := ((On.input e).pair (On.map len enumeration)).map duplicate
  refine (work.map fast.flatMap).congr ?_
  intro i
  simp only [length_unary, List.flatMap_map, entries]
  rw [← vals (size (F i)), List.flatMap_map]
  apply List.flatMap_congr
  intro j _
  simpa only [child, tag, Equiv.apply_symm_apply, Function.comp_apply] using
    spec ⟨i, key.symm j⟩

theorem On.lookup {xs : I → List B} {j : I → Nat} (d : B) (h : On e xs) (i : Small e j) :
    On e (fun a => ((xs a).drop (j a)).headD d) :=
  (((On.pair i h).map Poly.drop).map (Bits.Poly.head d)).congr (by simp)

theorem On.atIndex {x : I → Nat} (f : (i : I) → Fin (x i) → B)
    (h : On e (fun i => (List.finRange (x i)).map (f i)))
    (j : ∀ i, Fin (x i)) (small : Small e (fun i => (j i).val)) (d : B) :
    On e (fun i => f i (j i)) := by
  refine (h.lookup d small).congr ?_
  intro i
  rw [List.headD_eq_head?_getD, List.head?_drop, List.getElem?_eq_getElem (by simp)]
  simp

private theorem cut (n q : Nat) (le : q ≤ n) :
    (List.range n).flatMap (fun j => if j < q then [false] else []) = unary q := by
  induction n generalizing q with
  | zero =>
    have : q = 0 := by omega
    subst q
    rfl
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append]
    by_cases small : q ≤ n
    · simp [ih _ small, not_lt_of_ge small]
    have eq : q = n+1 := by omega
    subst q
    have same : (List.range n).flatMap (fun j => if j < n+1 then [false] else []) =
        (List.range n).flatMap (fun j => if j < n then [false] else []) := by
      apply List.flatMap_congr
      intro j hj
      have := List.mem_range.mp hj
      simp [this, this.trans (Nat.lt_succ_self _)]
    rw [same, ih n le_rfl]
    simp [unary, List.replicate_add]

theorem Small.cutoff {n q : I → Nat} (len : Small e n) (le : ∀ i, q i ≤ n i)
    (test : On (child e (fun i => Fin (n i))) (fun p => decide (p.2.val < q p.1))) :
    Small e q := by
  let f (i) (j : Fin (n i)) : Word := if j.val < q i then [false] else []
  have body : On (child e (fun i => Fin (n i))) (fun p => f p.1 p.2) := by
    refine (test.ite (On.const [false]) (On.const [])).congr ?_
    intro p
    simp [f]
  have h := On.loop (f := f) len body
  refine h.congr ?_
  intro i
  rw [← cut _ _ (le i), ← vals (n i), List.flatMap_map]
  rw [entries, List.flatMap_map]
  rfl

end B0013.Wide.Uniform
