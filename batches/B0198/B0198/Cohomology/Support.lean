module

public import B0198.Cohomology.Defs
import Mathlib.Tactic.Abel

public section

namespace B0198.Cohomology

section

variable {G M : Type} [Group G] [TopologicalSpace G] [AddCommGroup M]
  [DistribMulAction G M] {a b : G → G → M}

theorem boundary_zero : IsBoundary (0 : G → G → M) := by
  exact ⟨0, IsLocallyConstant.zero, by simp⟩

theorem IsBoundary.add (ha : IsBoundary a) (hb : IsBoundary b) : IsBoundary (a + b) := by
  obtain ⟨u, hu, du⟩ := ha
  obtain ⟨v, hv, dv⟩ := hb
  refine ⟨u + v, hu.add hv, fun g h => ?_⟩
  simp only [Pi.add_apply, smul_add, ← du, ← dv]
  abel

theorem IsBoundary.neg (ha : IsBoundary a) : IsBoundary (-a) := by
  obtain ⟨u, hu, du⟩ := ha
  refine ⟨-u, hu.neg, fun g h => ?_⟩
  simp only [Pi.neg_apply, smul_neg, ← du]
  abel

theorem IsBoundary.add_iff (ha : IsBoundary a) : IsBoundary (a + b) ↔ IsBoundary b :=
  ⟨fun h => by simpa using ha.neg.add h, ha.add⟩

end

variable {V : Type} {X : DiscreteModule} {Y : V → DiscreteModule}
  {r : ∀ v, Localization X (Y v)} {S : Set V} {z w : relativeCycles r}

theorem support_add (z w : relativeCycles r) :
    localSupport (z + w) ⊆ localSupport z ∪ localSupport w := by
  intro v hv
  by_contra hn
  obtain ⟨hz, hw⟩ := not_or.mp hn
  exact hv (IsBoundary.add (not_not.mp hz) (not_not.mp hw))

theorem support_neg (z : relativeCycles r) : localSupport (-z) ⊆ localSupport z := by
  intro v hv h
  exact hv (IsBoundary.neg h)

@[expose] def supportedSubgroup (r : ∀ v, Localization X (Y v)) (S : Set V) :
    AddSubgroup (relativeCycles r) where
  carrier := {z | Supported S z}
  zero_mem' := by
    have e : localSupport (0 : relativeCycles r) = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ h => h boundary_zero
    refine ⟨rfl, e.symm ▸ Set.finite_empty, ?_, ?_⟩
    · rw [e]
      exact Set.empty_subset _
    · intro v
      exact IsBoundary.add boundary_zero boundary_zero
  add_mem' := by
    rintro a b ⟨ha, fa, sa, ta⟩ ⟨hb, fb, sb, tb⟩
    refine ⟨?_, (fa.union fb).subset (support_add a b),
      (support_add a b).trans (Set.union_subset sa sb), fun v => ?_⟩
    · change a.val.1 + b.val.1 = 0
      rw [ha, hb, add_zero]
    · change IsBoundary (a.val.2 v + b.val.2 v + (a.val.2 v + b.val.2 v))
      rw [add_add_add_comm]
      exact (ta v).add (tb v)
  neg_mem' := by
    rintro a ⟨ha, fa, sa, ta⟩
    refine ⟨?_, fa.subset (support_neg a), (support_neg a).trans sa, fun v => ?_⟩
    · change -a.val.1 = 0
      rw [ha, neg_zero]
    · change IsBoundary (-a.val.2 v + -a.val.2 v)
      rw [← neg_add]
      exact (ta v).neg

theorem Supported.closed (hz : Supported S z) (v : V) : (Y v).d₂ (z.val.2 v) = 0 := by
  funext g h k
  rw [(z.property.2.2 v).2, hz.1]
  exact map_zero _

theorem support_add_iff (hu : ∀ v ∈ S, UniqueTwoTorsion (Y v))
    (hz : Supported S z) (hw : Supported S w) (v : V) :
    v ∈ localSupport (z + w) ↔ ¬ (v ∈ localSupport z ↔ v ∈ localSupport w) := by
  change ¬ IsBoundary (z.val.2 v + w.val.2 v) ↔
    ¬ (¬ IsBoundary (z.val.2 v) ↔ ¬ IsBoundary (w.val.2 v))
  by_cases ha : IsBoundary (z.val.2 v)
  · rw [ha.add_iff]
    tauto
  by_cases hb : IsBoundary (w.val.2 v)
  · rw [add_comm, hb.add_iff]
    tauto
  have e := hu v (hz.2.2.1 ha) _ _ (z.property.2.2 v).1 (w.property.2.2 v).1
    (hz.closed v) (hw.closed v) (hz.2.2.2 v) (hw.2.2.2 v) ha hb
  tauto

end B0198.Cohomology
