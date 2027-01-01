module

public import B0198.Arithmetic.RayEquivalence

@[expose] public section

namespace B0198.Arithmetic

open Filter Finset
open scoped Classical Topology

variable {K : Type*} [Field K] [NumberField K] {m : IntegralIdeal K}

noncomputable def rayIdeals (P : IntegralIdeal K → Prop) (Y : ℝ) (c : RayClass m) :=
  (idealsUpTo K Y).filter fun I => P I ∧ rayEquivalent m I (representative c)

theorem rayIdeals_disjoint (P : IntegralIdeal K → Prop) (Y : ℝ) (s : Finset (RayClass m)) :
    Set.PairwiseDisjoint (↑s : Set (RayClass m)) (rayIdeals (m := m) P Y) := by
  intro c _ d _ hcd
  apply disjoint_left.mpr
  intro I hi hj
  have hc := (mem_filter.mp hi).2.2
  have hd := (mem_filter.mp hj).2.2
  exact hcd ((representative_eq c d).mp (hc.symm.trans hd))

theorem ray_count_sum (P : IntegralIdeal K → Prop) (Y : ℝ) (s : Finset (RayClass m)) :
    ((s.biUnion (rayIdeals P Y)).card : ℝ) =
      ∑ c ∈ s, rayCount m (representative c) P Y := by
  rw [card_biUnion (rayIdeals_disjoint P Y s), Nat.cast_sum]
  rfl

theorem ray_count_sum_limit {P : IntegralIdeal K → Prop} {c : ℝ}
    (hl : ∀ I : IntegralIdeal K, IsCoprime I.val m.val →
      Tendsto (fun Y => rayCount m I P Y / Y) atTop (𝓝 c)) (s : Finset (RayClass m)) :
    Tendsto (fun Y => ((s.biUnion (rayIdeals P Y)).card : ℝ) / Y) atTop (𝓝 (s.card * c)) := by
  have h : (s.card : ℝ) * c = ∑ _ ∈ s, c := by simp
  simp_rw [ray_count_sum, sum_div, h]
  exact tendsto_finsetSum _ fun i _ => hl _ (representative_coprime i)

theorem rayClass_finite_of_limit {P : IntegralIdeal K → Prop} {c : ℝ} (hc : 0 < c)
    (hl : ∀ I : IntegralIdeal K, IsCoprime I.val m.val →
      Tendsto (fun Y => rayCount m I P Y / Y) atTop (𝓝 c)) : Finite (RayClass m) := by
  obtain ⟨C, _, hC⟩ := idealCount_linear_bound K
  by_contra hn
  have : Infinite (RayClass m) := ⟨hn⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (C / c)
  obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq (RayClass m) n
  have h : (s.card : ℝ) * c ≤ C := by
    apply le_of_tendsto (ray_count_sum_limit hl s)
    filter_upwards [eventually_gt_atTop 0] with Y hY
    have hu : s.biUnion (rayIdeals P Y) ⊆ idealsUpTo K Y := by
      intro I hi
      obtain ⟨i, _, h⟩ := mem_biUnion.mp hi
      exact (mem_filter.mp h).1
    exact (div_le_iff₀ hY).mpr ((Nat.cast_le.mpr (card_le_card hu)).trans (hC Y hY.le))
  rw [hs] at h
  exact (div_lt_iff₀ hc |>.mp hn).not_ge h

end B0198.Arithmetic
