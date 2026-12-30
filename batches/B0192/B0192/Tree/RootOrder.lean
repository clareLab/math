module

public import B0192.Tree.IntegralRepresentation
public import B0192.Tree.Relator

public section

namespace B0192

universe u

variable {ι : Type u}

theorem finite_support_freeGroup (w : FreeGroup ι) :
    ∃ s : Finset ι, ∀ H : Subgroup (FreeGroup ι), (∀ i ∈ s, FreeGroup.of i ∈ H) → w ∈ H := by
  classical
  induction w with
  | one => exact ⟨∅, fun H _ => H.one_mem⟩
  | of i => exact ⟨{i}, fun _ h => h i (Finset.mem_singleton_self _)⟩
  | inv_of _ h =>
    obtain ⟨s, hs⟩ := h
    exact ⟨s, fun H hh => H.inv_mem (hs H hh)⟩
  | mul _ _ h h' =>
    obtain ⟨s, hs⟩ := h
    obtain ⟨t, ht⟩ := h'
    refine ⟨s ∪ t, fun H hh => H.mul_mem (hs H ?_) (ht H ?_)⟩
    · exact fun i hi => hh i (Finset.mem_union.mpr (.inl hi))
    · exact fun i hi => hh i (Finset.mem_union.mpr (.inr hi))

theorem exists_map_nat_ne_one {w : FreeGroup ι} (hw : w ≠ 1) :
    ∃ f : ι → ℕ, FreeGroup.map f w ≠ 1 := by
  classical
  obtain ⟨s, hs⟩ := finite_support_freeGroup w
  let e := Fintype.equivFin s
  let f (i : ι) := if h : i ∈ s then (e ⟨i, h⟩).val else 0
  have hi : Function.Injective (f ∘ (Subtype.val : s → ι)) := by
    intro x y he
    apply e.injective
    apply Fin.ext
    simpa [f, x.2, y.2] using he
  let j := FreeGroup.map (Subtype.val : s → ι)
  obtain ⟨z, rfl⟩ := hs j.range (fun i h => ⟨FreeGroup.of ⟨i, h⟩, rfl⟩)
  refine ⟨f, fun h => hw ?_⟩
  change FreeGroup.map f (FreeGroup.map _ z) = 1 at h
  rw [FreeGroup.map.comp] at h
  rw [show z = 1 from FreeGroup.map_injective hi (h.trans (map_one _).symm), map_one]

theorem exists_finite_order_image {w : FreeGroup ι} (hw : w ≠ 1)
    {n : ℕ} (hn : 0 < n) :
    ∃ (F : Type) (_ : Group F) (_ : Finite F) (q : FreeGroup ι →* F), orderOf (q w) = n := by
  obtain ⟨f, hf⟩ := exists_map_nat_ne_one hw
  let g := (FreeGroup.lift (IntegralMatrix.generator n)).comp (FreeGroup.map f)
  have hg : g w ≠ 1 := fun h =>
    hf (IntegralMatrix.injective_lift_generator hn (h.trans (map_one _).symm))
  obtain ⟨m, hm, he⟩ := IntegralMatrix.exists_orderOf_reduceUnit hn hg
    (IntegralMatrix.reduceUnit_lift_generator n _)
  have : NeZero m := ⟨hm.ne'⟩
  exact ⟨_, inferInstance, inferInstance, (IntegralMatrix.reduceUnit m).comp g, he⟩

theorem finite_quotient_power_relator {w : FreeGroup ι} (hw : w ≠ 1)
    {n : ℕ} (hn : 0 < n) :
    ∃ (F : Type) (_ : Group F) (_ : Finite F)
      (q : (FreeGroup ι ⧸ Subgroup.normalClosure {w ^ n}) →* F),
      Function.Surjective q ∧ orderOf (q (QuotientGroup.mk w)) = n := by
  obtain ⟨F, fG, fF, p, hp⟩ := exists_finite_order_image hw hn
  let H := Subgroup.normalClosure {w ^ n}
  have hh : H ≤ p.ker := by
    apply Subgroup.normalClosure_le_normal
    apply Set.singleton_subset_iff.mpr
    change p (w ^ n) = 1
    rw [map_pow, ← orderOf_dvd_iff_pow_eq_one, hp]
  let q := QuotientGroup.lift H p hh
  refine ⟨q.range, inferInstance, inferInstance, q.rangeRestrict, q.rangeRestrict_surjective, ?_⟩
  rw [← orderOf_injective q.range.subtype Subtype.coe_injective]
  exact hp

theorem orderOf_power_relator {w : FreeGroup ι} (hw : w ≠ 1) {n : ℕ} (hn : 0 < n) :
    orderOf (QuotientGroup.mk' (Subgroup.normalClosure {w ^ n}) w) = n := by
  obtain ⟨F, fG, fF, q, _, hq⟩ := finite_quotient_power_relator hw hn
  apply Nat.dvd_antisymm
  · rw [orderOf_dvd_iff_pow_eq_one, ← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Set.mem_singleton _))
  have hd := orderOf_map_dvd q (QuotientGroup.mk w)
  rw [hq] at hd
  exact hd

theorem not_torsionFree_power_relator {w : FreeGroup ι} (hw : w ≠ 1)
    {n : ℕ} (hn : 2 ≤ n) :
    ¬ IsTorsionFreeGroup (FreeGroup ι ⧸ Subgroup.normalClosure {w ^ n}) := by
  intro ht
  have he := orderOf_power_relator hw (show 0 < n by omega)
  have hh := ht _ (orderOf_pos_iff.mp (lt_of_lt_of_eq (show 0 < n by omega) he.symm))
  have := he.symm.trans (orderOf_eq_one_iff.mpr hh)
  omega

end B0192
