module

public import B0192.Tree.Relator

@[expose] public section

namespace B0192

open FreeGroup (of mk mk_eq_inv_of mk_eq_of toWord_inv invRev toWord_mul_sublist mul_mk mk_toWord)

universe u

variable {ι : Type u} [DecidableEq ι]

def omitGenerator (a : ι) : FreeGroup ι →* FreeGroup ι :=
  FreeGroup.lift fun b => if b = a then 1 else of b

theorem omitGenerator_of (a b : ι) : omitGenerator a (of b) = if b = a then 1 else of b :=
  FreeGroup.lift_apply_of

theorem length_omitGenerator (a : ι) (l : List (ι × Bool)) :
    (omitGenerator a (mk l)).toWord.length ≤ l.length := by
  induction l with
  | nil => rw [show mk ([] : List (ι × Bool)) = 1 from rfl, map_one]; simp
  | cons p l ih =>
    rw [show mk (p :: l) = mk [p] * mk l from rfl, map_mul, List.length_cons]
    refine (toWord_mul_sublist _ _).length_le.trans ?_
    rw [List.length_append]
    have h : (omitGenerator a (mk [p])).toWord.length ≤ 1 := by
      rcases p with ⟨b, _ | _⟩
      · rw [mk_eq_inv_of, map_inv, omitGenerator_of]
        split <;> simp [toWord_inv, invRev]
      · rw [mk_eq_of, omitGenerator_of]
        split <;> simp
    omega

theorem omitGenerator_shorter {w : FreeGroup ι} {a : ι} {b : Bool} {l : List (ι × Bool)}
    (h : w.toWord = (a, b) :: l) :
    (omitGenerator a w).toWord.length < w.toWord.length := by
  have he : w = mk [(a, b)] * mk l := by
    rw [mul_mk, ← mk_toWord (x := w), h]; rfl
  have hz : omitGenerator a (mk [(a, b)]) = 1 := by
    cases b <;> simp [mk_eq_inv_of, mk_eq_of, omitGenerator_of]
  have hh : omitGenerator a w = omitGenerator a (mk l) := by
    rw [he, map_mul, hz, one_mul]
  rw [hh, h, List.length_cons]
  exact Nat.lt_succ_of_le (length_omitGenerator a l)

theorem normalClosure_eq_of_isConj {G : Type*} [Group G] {x y : G} (h : IsConj x y) :
    Subgroup.normalClosure {x} = Subgroup.normalClosure {y} := by
  have hl {a b : G} (h : IsConj a b) : Subgroup.normalClosure {b} ≤
      Subgroup.normalClosure {a} := by
    obtain ⟨z, rfl⟩ := isConj_iff.mp h
    apply Subgroup.normalClosure_le_normal
    rw [Set.singleton_subset_iff]
    exact Subgroup.Normal.conj_mem a
      (Subgroup.subset_normalClosure (Set.mem_singleton a)) _
  exact le_antisymm (hl h.symm) (hl h)

theorem shortest_relator_not_conjugate {w : FreeGroup ι} {a : ι} {b : Bool}
    {l : List (ι × Bool)} (h : w.toWord = (a, b) :: l)
    (hm : ∀ y : FreeGroup ι, Subgroup.normalClosure {y} = Subgroup.normalClosure {w} →
      w.toWord.length ≤ y.toWord.length) {y : FreeGroup ι}
    (hy : omitGenerator a y = y) : ¬ IsConj w y := by
  intro hc
  have hh : IsConj (omitGenerator a w) y := by
    obtain ⟨t, ht⟩ := isConj_iff.mp hc
    exact isConj_iff.mpr ⟨omitGenerator a t, by rw [← map_inv, ← map_mul, ← map_mul, ht, hy]⟩
  exact (omitGenerator_shorter h).not_ge (hm _ (normalClosure_eq_of_isConj (hh.trans hc.symm)))

end B0192
