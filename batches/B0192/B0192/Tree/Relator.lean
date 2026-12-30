module

public import B0192.Propositions
public import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
public import Mathlib.GroupTheory.QuotientGroup.Basic

public section

namespace B0192

open FreeGroup FreeGroup.reduceCyclically

universe u

variable {ι : Type u}

theorem toWord_length_pow [DecidableEq ι] (g : FreeGroup ι) (hg : g ≠ 1)
    (n : ℕ) (hn : 2 ≤ n) : g.toWord.length < (g ^ n).toWord.length := by
  have he := conj_conjugator_reduceCyclically g.toWord
  have hne : reduceCyclically g.toWord ≠ [] := by
    intro h
    have hh := congrArg FreeGroup.mk he
    rw [h, List.append_nil, ← mul_mk, ← inv_mk, mul_inv_cancel, mk_toWord] at hh
    exact hg hh.symm
  have hpos := List.length_pos_iff.mpr hne
  have hh := congrArg List.length he
  simp only [List.length_append] at hh
  have hl := Nat.mul_le_mul_right (reduceCyclically g.toWord).length hn
  rw [toWord_pow, reduce_flatten_replicate isReduced_toWord, ite_eq_right (by omega)]
  have hf (l : List (ι × Bool)) (k : ℕ) :
      (List.replicate k l).flatten.length = k * l.length := by
    induction k with
    | zero => simp
    | succ k ih => rw [List.replicate_succ, List.flatten_cons, List.length_append, ih,
        Nat.succ_mul, add_comm]
  simp only [List.length_append, hf]
  omega

theorem normalClosure_eq_of_pow {G : Type*} [Group G] {r a : G} {n : ℕ}
    (ht : IsTorsionFreeGroup (G ⧸ Subgroup.normalClosure {r})) (hn : 0 < n) (hr : r = a ^ n) :
    Subgroup.normalClosure {a} = Subgroup.normalClosure {r} := by
  let q := QuotientGroup.mk' (Subgroup.normalClosure {r})
  have hq : q r = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Set.mem_singleton r))
  have ha : q a = 1 := ht _ (isOfFinOrder_iff_pow_eq_one.mpr
    ⟨n, hn, by rw [← map_pow, ← hr, hq]⟩)
  apply le_antisymm
  · exact Subgroup.normalClosure_le_normal
      (Set.singleton_subset_iff.mpr ((QuotientGroup.eq_one_iff _).mp ha))
  · apply Subgroup.normalClosure_le_normal
    rw [Set.singleton_subset_iff, hr]
    exact Subgroup.pow_mem _ (Subgroup.subset_normalClosure (Set.mem_singleton a)) n

theorem exists_shortest_relator [DecidableEq ι] (r : FreeGroup ι) :
    ∃ w : FreeGroup ι, Subgroup.normalClosure {w} = Subgroup.normalClosure {r} ∧
      ∀ y : FreeGroup ι, Subgroup.normalClosure {y} = Subgroup.normalClosure {w} →
        w.toWord.length ≤ y.toWord.length := by
  classical
  let p (n : ℕ) := ∃ w : FreeGroup ι, Subgroup.normalClosure {w} = Subgroup.normalClosure {r} ∧
    w.toWord.length = n
  have hh : ∃ n, p n := ⟨_, r, rfl, rfl⟩
  obtain ⟨w, hw, he⟩ := Nat.find_spec hh
  exact ⟨w, hw, fun y hy => he.trans_le (Nat.find_min' hh ⟨y, hy.trans hw, rfl⟩)⟩

theorem shortest_relator_not_power [DecidableEq ι] {w : FreeGroup ι}
    (ht : IsTorsionFreeGroup (FreeGroup ι ⧸ Subgroup.normalClosure {w})) (hw : w ≠ 1)
    (hm : ∀ y : FreeGroup ι, Subgroup.normalClosure {y} = Subgroup.normalClosure {w} →
      w.toWord.length ≤ y.toWord.length) (y : FreeGroup ι) (n : ℕ) (hn : 2 ≤ n) :
    w ≠ y ^ n := by
  intro he
  have hy : y ≠ 1 := fun h => hw (by rw [he, h, one_pow])
  exact (toWord_length_pow y hy n hn).not_ge
    (by rw [← he]; exact hm y (normalClosure_eq_of_pow ht (by omega) he))

end B0192
