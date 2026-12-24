module

public import B0009.WeightedTrace

@[expose] public section

open B0009.Statements

namespace B0009.Pebbling.Repeated.Downloads
open Finset Resolution XorPebbling

def names (p : Shape) := blocks (formula p.graph)
def realized (p : Shape) (k : Nat) (D : Family) :=
  Realizable D (xorSubst (bits k)) (names p)

def Reach (p : Shape) (k : Nat) (D E : Family) (d : Nat) : Prop :=
  ∃ X : Finset Nat, X ⊆ p.vertices ∧ X.card ≤ d ∧
    ∀ a, realized p k D a → a p.graph.target = false →
      (∀ v ∈ X, Sat idSubst a (axiomAt p.graph v)) → realized p k E a

variable {p : Shape} {k d l z n s : Nat} {D E F : Family} {weight : Family → Nat}

theorem Reach.id (p : Shape) (k : Nat) (D : Family) : Reach p k D D 0 :=
  ⟨∅, empty_subset _, le_rfl, fun _ h _ _ => h⟩

theorem Reach.join (a : Reach p k D E d) (b : Reach p k E F n) : Reach p k D F (d+n) := by
  obtain ⟨X, hx, sx, u⟩ := a
  obtain ⟨Y, hy, sy, v⟩ := b
  refine ⟨X ∪ Y, union_subset hx hy, (card_union_le ..).trans (Nat.add_le_add sx sy), ?_⟩
  intro t h no ok
  exact v t (u t h no (fun i hi => ok i (mem_union_left _ hi))) no
    (fun i hi => ok i (mem_union_right _ hi))

theorem Reach.free (p : Shape) (k : Nat) (weaker : ∀ a, Models D a → Models E a) :
    Reach p k D E 0 := by
  refine ⟨∅, empty_subset _, le_rfl, ?_⟩
  rintro a ⟨x, hx, eq⟩ _ _
  exact ⟨x, weaker x hx, eq⟩

theorem Reach.one (act : Move ((problem p.graph k).image asDNF) Semantic D E d l) :
    Reach p k D E d := by
  cases act with
  | infer reason =>
    apply Reach.free
    intro a ha U hu
    rcases mem_insert.mp hu with rfl | old
    · exact reason a ha
    · exact ha _ old
  | drop _ => exact Reach.free _ _ (fun a ha U hu => ha _ (mem_erase.mp hu).2)
  | @load Z src =>
    obtain ⟨A, ha, rfl⟩ := mem_image.mp src
    obtain ⟨C, hc, ent⟩ := (correct k (formula p.graph)).origin A ha
    have extend (a : Assignment) (ok : realized p k D a) (yes : Sat idSubst a C) :
        realized p k (insert (asDNF A) D) a := by
      obtain ⟨x, hx, eq⟩ := ok
      obtain ⟨u, hu, on⟩ := yes
      have hit : Sat (xorSubst (bits k)) x C :=
        ⟨u, hu, (eq _ (mem_blocks hc hu)).trans on⟩
      refine ⟨x, ?_, eq⟩
      intro Y hy
      rcases mem_insert.mp hy with rfl | old
      · exact (clause_iff ..).mpr (ent x hit)
      · exact hx _ old
    rcases mem_insert.mp hc with rfl | ax
    · exact ⟨∅, empty_subset _, by simp, fun a ok no _ =>
        extend a ok ⟨_, mem_singleton_self _, no⟩⟩
    · obtain ⟨v, hv, rfl⟩ := mem_image.mp ax
      exact ⟨{v}, singleton_subset_iff.mpr hv, by simp,
        fun a ok _ yes => extend a ok (yes v (mem_singleton_self _))⟩

structure Checkpoints (p : Shape) (k s : Nat) (weight : Family → Nat)
    (D : Family) (d z : Nat) (S : Nat → Family) : Prop where
  last : S d = D
  valid : ∀ i ≤ d, Within k s (S i)
  first : ∀ a, Models (S 0) a
  span : ∀ i j, i ≤ j → j ≤ d → Reach p k (S i) (S j) (j-i)
  total : ∑ i ∈ range d, weight (S i) = z

theorem exists_checkpoints (h : WeightedTrace (problem p.graph k) k s Semantic weight D d l z) :
    ∃ S, Checkpoints p k s weight D d z S := by
  induction h with
  | start =>
    refine ⟨fun _ => ∅, rfl, by simp [Within], by simp [Models], ?_, by simp⟩
    intro i j _ hj
    rw [Nat.sub_eq_zero_of_le (by omega : j ≤ i)]
    exact Reach.id ..
  | @next D E d l z a b prev act ok ih =>
    obtain ⟨S, old⟩ := ih
    let T (i : Nat) := if i < d+a then S i else E
    have ha : a ≤ 1 := by cases act <;> decide
    refine ⟨T, ite_eq_right (by omega), ?_, ?_, ?_, ?_⟩
    · intro i hi
      unfold T
      split
      · exact old.valid i (by omega)
      · exact ok
    · unfold T
      split
      · exact old.first
      · have init : ∀ x, Models D x := by rw [← old.last, show d = 0 by omega]; exact old.first
        intro x Y hy
        cases act with
        | load => omega
        | infer reason =>
          rcases mem_insert.mp hy with rfl | mem
          · exact reason x (init x)
          · exact init x _ mem
        | drop => exact init x _ (mem_erase.mp hy).2
    · intro i j le endAt
      by_cases eq : i = j
      · subst j
        rw [Nat.sub_self]
        exact Reach.id ..
      have left : i < d+a := by omega
      rw [show T i = S i from ite_eq_left left]
      by_cases early : j < d+a
      · rw [show T j = S j from ite_eq_left early]
        exact old.span i j le (by omega)
      have past := old.span i d (by omega) le_rfl
      rw [old.last] at past
      rw [show T j = E from ite_eq_right early, show j-i = d-i+a by omega]
      exact past.join (Reach.one act)
    · have sum : ∑ i ∈ range (d+a), weight (T i) = ∑ i ∈ range (d+a), weight (S i) :=
        sum_congr rfl fun _ hi => by rw [show T _ = _ from ite_eq_left (mem_range.mp hi)]
      rw [sum]
      rcases show a = 0 ∨ a = 1 by omega with rfl | rfl
      · simpa using old.total
      · rw [sum_range_succ, old.total, old.last, one_mul]

end B0009.Pebbling.Repeated.Downloads
