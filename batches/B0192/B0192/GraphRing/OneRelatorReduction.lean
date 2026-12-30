module

public import B0192.GraphRing.GeneratorElimination
public import B0192.Tree.GeneratorPartition

public section

namespace B0192

universe u

variable {G H : Type u} [Group G] [Group H]

theorem isHereditarilyHughesFreeEmbeddable_of_mulEquiv (e : G ≃* H)
    (hg : IsHereditarilyHughesFreeEmbeddable G) : IsHereditarilyHughesFreeEmbeddable H := by
  intro L
  exact isHughesFreeEmbeddable_of_mulEquiv
    (L.equivMapOfInjective e.symm.toMonoidHom e.symm.injective).symm (hg _)

theorem isTorsionFreeGroup_of_mulEquiv (e : G ≃* H)
    (ht : IsTorsionFreeGroup G) : IsTorsionFreeGroup H := by
  intro x hx
  obtain ⟨n, hn, he⟩ := isOfFinOrder_iff_pow_eq_one.mp hx
  have hh := ht (e.symm x) (isOfFinOrder_iff_pow_eq_one.mpr
    ⟨n, hn, by rw [← map_pow, he, map_one]⟩)
  exact e.symm.injective (hh.trans (map_one _).symm)

theorem isConj_map {x y : G} (f : G →* H) (h : IsConj x y) : IsConj (f x) (f y) := by
  obtain ⟨z, rfl⟩ := isConj_iff.mp h
  exact isConj_iff.mpr ⟨f z, by rw [map_mul, map_mul, map_inv]⟩

theorem normalClosure_eq_of_zpow {a : G} (n : ℤ) (hn : n ≠ 0)
    (h : IsTorsionFreeGroup (G ⧸ Subgroup.normalClosure {a ^ n})) :
    Subgroup.normalClosure {a} = Subgroup.normalClosure {a ^ n} := by
  cases n with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, zpow_natCast] at h ⊢
    exact normalClosure_eq_of_pow h (Nat.pos_of_ne_zero (show m ≠ 0 from
      fun hm => hn (by rw [hm]; rfl))) rfl
  | negSucc m =>
    rw [zpow_negSucc, ← inv_pow] at h ⊢
    rw [← normalClosure_eq_of_pow h (Nat.succ_pos m) rfl]
    apply le_antisymm
    · apply Subgroup.normalClosure_le_normal
      apply Set.singleton_subset_iff.mpr
      change a ∈ Subgroup.normalClosure {a⁻¹}
      rw [← inv_mem_iff]
      exact Subgroup.subset_normalClosure (Set.mem_singleton _)
    · apply Subgroup.normalClosure_le_normal
      apply Set.singleton_subset_iff.mpr
      change a⁻¹ ∈ Subgroup.normalClosure {a}
      rw [inv_mem_iff]
      exact Subgroup.subset_normalClosure (Set.mem_singleton _)

theorem hereditary_embedding_of_shortest_relator (hg : OneRelatorProductHereditary.{u})
    {ι : Type u} [DecidableEq ι] (w : FreeGroup ι)
    (ht : IsTorsionFreeGroup (FreeGroup ι ⧸ Subgroup.normalClosure {w}))
    (hm : ∀ y : FreeGroup ι, Subgroup.normalClosure {y} = Subgroup.normalClosure {w} →
      w.toWord.length ≤ y.toWord.length) :
    IsHereditarilyHughesFreeEmbeddable (FreeGroup ι ⧸ Subgroup.normalClosure {w}) := by
  by_cases hw : w = 1
  · subst w
    intro L
    exact (lewin_subgroups_of_retraction (r := (1 : FreeGroup ι))
      (MonoidHom.id _) rfl (fun _ => rfl) L).isHughesFreeEmbeddable
  obtain ⟨⟨a, b⟩, l, hl⟩ := List.exists_cons_of_ne_nil
    (show w.toWord ≠ [] from mt FreeGroup.toWord_eq_nil_iff.mp hw)
  obtain ⟨e, he, he'⟩ := exists_generator_partition a
  let r := e.symm w
  have hr : e r = w := e.apply_symm_apply _
  by_cases h : ∃ x, IsConj r (Monoid.Coprod.inl x)
  · obtain ⟨x, hx⟩ := h
    obtain ⟨n, hn⟩ := he x
    have hc := isConj_map e.toMonoidHom hx
    change IsConj (e r) (e _) at hc
    rw [hr, hn] at hc
    have hn' : n ≠ 0 := by
      intro hz
      rw [hz, zpow_zero] at hc
      exact hw (isConj_one_left.mp hc)
    have hq := normalClosure_eq_of_isConj hc
    have ht' := isTorsionFreeGroup_of_mulEquiv (QuotientGroup.quotientMulEquivOfEq hq) ht
    apply hereditary_embedding_of_generator_elimination a 1 w (Subgroup.one_mem _)
    rw [inv_one, mul_one]
    exact hq.trans (normalClosure_eq_of_zpow n hn' ht').symm
  have h₁ (x) : ¬ IsConj r (Monoid.Coprod.inl x) := fun hx => h ⟨x, hx⟩
  have h₂ (y) : ¬ IsConj r (Monoid.Coprod.inr y) := by
    intro hy
    apply shortest_relator_not_conjugate hl hm (he' y)
    rw [← hr]
    exact isConj_map e.toMonoidHom hy
  have h₃ (x) (n : ℕ) (hn : 2 ≤ n) : r ≠ x ^ n := by
    intro hx
    exact shortest_relator_not_power ht hw hm (e x) n hn
      (hr.symm.trans ((congrArg e hx).trans (map_pow e x n)))
  have hh := hg _ _ r (isHereditarilyHughesFreeEmbeddable_freeGroup _)
    (isHereditarilyHughesFreeEmbeddable_freeGroup _) h₁ h₂ h₃
  apply isHereditarilyHughesFreeEmbeddable_of_mulEquiv
    (QuotientGroup.congr (Subgroup.normalClosure {r}) (Subgroup.normalClosure {w}) e ?_) hh
  rw [Subgroup.map_normalClosure _ _ e.surjective, Set.image_singleton]
  exact congrArg (fun z => Subgroup.normalClosure {z}) hr

theorem oneRelatorEmbedding_of_productHereditary (hg : OneRelatorProductHereditary.{u}) :
    OneRelatorEmbedding.{u} := by
  classical
  intro ι r ht
  obtain ⟨w, hw, hm⟩ := exists_shortest_relator r
  let e := QuotientGroup.quotientMulEquivOfEq hw
  exact isHereditarilyHughesFreeEmbeddable_of_mulEquiv e
    (hereditary_embedding_of_shortest_relator hg w (isTorsionFreeGroup_of_mulEquiv e.symm ht) hm)

end B0192
