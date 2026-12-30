module

public import B0192.CrossedProduct.HNNLetter
public import B0192.GraphRing.AlternatingProduct

@[expose] public section

namespace B0192

universe u

variable {ι : Type u}

theorem shortest_conjugate [DecidableEq ι] (w : FreeGroup ι) :
    ∃ x, IsConj w x ∧ ∀ y, IsConj w y → x.toWord.length ≤ y.toWord.length := by
  classical
  let p (n : ℕ) := ∃ x, IsConj w x ∧ x.toWord.length = n
  have hp : ∃ n, p n := ⟨_, w, .refl _, rfl⟩
  obtain ⟨x, hx, he⟩ := Nat.find_spec hp
  exact ⟨x, hx, fun y hy => he.trans_le (Nat.find_min' hp ⟨y, hy, rfl⟩)⟩

theorem exists_letter_not_conjugate {w : FreeGroup ι} (hw : w ≠ 1) :
    ∃ t : ι, ∀ b : complementarySubgroup t, ¬ IsConj w b.val := by
  classical
  obtain ⟨x, hx, hm⟩ := shortest_conjugate w
  have hn : x ≠ 1 := fun h => hw (isConj_one_left.mp (h ▸ hx))
  obtain ⟨⟨t, b⟩, L, he⟩ := List.exists_cons_of_ne_nil
    (mt FreeGroup.toWord_eq_nil_iff.mp hn)
  have ho : ∀ a : complementarySubgroup t, omitGenerator t a.val = a.val := by
    refine letterSubgroup_ext {t}ᶜ _ (complementarySubgroup t).subtype ?_
    intro i hi
    rw [omitGenerator_of, ite_eq_right (show i ≠ t from hi)]
    rfl
  refine ⟨t, fun a ha => ?_⟩
  have h := (omitGenerator t).map_isConj (hx.symm.trans ha)
  rw [ho] at h
  exact (omitGenerator_shorter he).not_ge (hm _ (ha.trans h.symm))

abbrev letterPairs (t : ι) := letterSubgroup {t} × complementarySubgroup t

def letterProduct (t : ι) (L : List (letterPairs t)) :=
  alternatingProduct (letterSubgroup {t}).subtype (complementarySubgroup t).subtype L

theorem exists_alternating_conjugate {w : FreeGroup ι} (hw : w ≠ 1) :
    ∃ t : ι, (∃ z : ℤ, IsConj w (FreeGroup.of t ^ z)) ∨
      ∃ L : List (letterPairs t), IsConj w (letterProduct t L) ∧ 0 < L.length ∧
        (∀ x ∈ L, x.1 ≠ 1 ∧ x.2 ≠ 1) ∧
        ∀ M, IsConj (letterProduct t L) (letterProduct t M) → L.length ≤ M.length := by
  obtain ⟨t, ht⟩ := exists_letter_not_conjugate hw
  refine ⟨t, ?_⟩
  by_cases h : ∃ a : letterSubgroup {t}, IsConj w a.val
  · obtain ⟨a, ha⟩ := h
    have hm : a.val ∈ Subgroup.zpowers (FreeGroup.of t) := by
      rw [Subgroup.zpowers_eq_closure, ← Set.image_singleton]
      exact a.2
    obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp hm
    exact .inl ⟨z, by rwa [hz]⟩
  have hl (a : letterSubgroup {t}) : ¬ IsConj w a.val := fun ha => h ⟨a, ha⟩
  obtain ⟨L, hc, hn, he, hm⟩ := (isAmalgam_letterSubgroup {t}).exists_cyclically_reduced hl ht
  exact .inr ⟨L, hc, hn, he, fun M hM => hm M (hc.trans hM)⟩

theorem normalClosure_zpow_natAbs {G : Type*} [Group G] (x : G) (z : ℤ) :
    Subgroup.normalClosure {x ^ z} = Subgroup.normalClosure {x ^ z.natAbs} := by
  cases z with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast, Int.natAbs_natCast]
  | negSucc n =>
    rw [zpow_negSucc, Int.natAbs_negSucc]
    apply le_antisymm <;> apply Subgroup.normalClosure_le_normal <;>
      apply Set.singleton_subset_iff.mpr
    · exact inv_mem (Subgroup.subset_normalClosure (Set.mem_singleton _))
    rw [SetLike.mem_coe, ← inv_mem_iff]
    exact Subgroup.subset_normalClosure (Set.mem_singleton _)

end B0192
