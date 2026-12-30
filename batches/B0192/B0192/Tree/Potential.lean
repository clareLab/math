module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Tactic.Abel

@[expose] public section

namespace B0192

open SimpleGraph

variable {V A : Type*} {Γ : SimpleGraph V} [AddCommGroup A]

def walkSum (E : V → V → A) {a b : V} (q : Γ.Walk a b) : A :=
  (q.darts.map fun d => E d.fst d.snd).sum

theorem walkSum_append (E : V → V → A) {a b c : V} (q : Γ.Walk a b) (r : Γ.Walk b c) :
    walkSum E (q.append r) = walkSum E q + walkSum E r := by
  simp only [walkSum, Walk.darts_append, List.map_append, List.sum_append]

theorem walkSum_concat (E : V → V → A) {a b c : V} (q : Γ.Walk a b) (h : Γ.Adj b c) :
    walkSum E (q.concat h) = walkSum E q + E b c := by
  simp only [walkSum, Walk.darts_concat, List.concat_eq_append, List.map_append,
    List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]

theorem walkSum_cons (E : V → V → A) {a b c : V} (h : Γ.Adj a b) (q : Γ.Walk b c) :
    walkSum E (Walk.cons h q) = E a b + walkSum E q := by
  simp only [walkSum, Walk.darts_cons, List.map_cons, List.sum_cons]

theorem walkSum_nil (E : V → V → A) (a : V) : walkSum E (Walk.nil : Γ.Walk a a) = 0 := by
  simp only [walkSum, Walk.darts_nil, List.map_nil, List.sum_nil]

theorem exists_potential_of_isTree (hΓ : Γ.IsTree) (E : V → V → A)
    (hE : ∀ x y, Γ.Adj x y → E y x = -E x y) :
    ∃ P : V → A, ∀ x y, Γ.Adj x y → P y - P x = E x y := by
  classical
  obtain ⟨x₀⟩ := hΓ.connected.nonempty
  choose p hp hpu using hΓ.existsUnique_path x₀
  refine ⟨fun x => walkSum E (p x), fun x y hxy => ?_⟩
  by_cases hy : y ∈ (p x).support
  · have h1 : (p x).takeUntil y hy = p y := hpu y _ ((hp x).takeUntil hy)
    have hpath : (Walk.cons hxy.symm Walk.nil : Γ.Walk y x).IsPath :=
      (Walk.cons_isPath_iff _ _).2 ⟨Walk.IsPath.nil, by simpa using hxy.symm.ne⟩
    have h2 : (p x).dropUntil y hy = Walk.cons hxy.symm Walk.nil :=
      (hΓ.existsUnique_path y x).unique ((hp x).dropUntil hy) hpath
    have h3 := congrArg (walkSum E) ((p x).take_spec hy)
    rw [walkSum_append, h1, h2, walkSum_cons, walkSum_nil, add_zero, hE x y hxy] at h3
    simp only
    rw [← h3]
    abel
  · have h1 : (p x).concat hxy = p y := hpu y _ ((hp x).concat hy hxy)
    simp only
    rw [← h1, walkSum_concat]
    abel

theorem potential_sub_eq_walkSum {E : V → V → A} {P : V → A}
    (hP : ∀ x y, Γ.Adj x y → P y - P x = E x y) {a b : V} (q : Γ.Walk a b) :
    P b - P a = walkSum E q := by
  induction q with
  | nil => rw [walkSum_nil, sub_self]
  | cons h q ih =>
    rw [walkSum_cons, ← ih, ← hP _ _ h]
    abel

end B0192
