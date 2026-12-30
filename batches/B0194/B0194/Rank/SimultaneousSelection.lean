module

public import B0194.Rank.PPSelection

@[expose] public noncomputable section

namespace B0194.PPSubspace

open InvariantSubspace Filter Topology
open scoped Classical

variable {ι G : Type*} [Group G] [Fintype ι] {d : ℕ}

theorem selection_self_one {W : InvariantSubspace ι G} (hw : PPClosure W) :
    selection W 1 = W := by
  have ha := isDimension.mono (inf_le_right : W ⊓ selection W 1 ≤ selection W 1)
  have he := objective_le W 1 hw
  rw [inf_idem, one_mul, one_mul] at he
  have h := eq_of_le_of_dim_le (W ⊓ selection W 1) _ inf_le_right (by linarith)
  refine le_antisymm (h.ge.trans inf_le_left) (le_selection W 1 hw ?_)
  rw [inf_idem, one_mul, one_mul]
  linarith

theorem finite_dimensions (hd : RankDenominator G d) (hp : 0 < d)
    (X : ℝ → InvariantSubspace ι G) (hx : ∀ t, PPClosure (X t)) :
    (Set.range fun t => dim (X t)).Finite := by
  have hr : (0 : ℝ) < d := by exact_mod_cast hp
  refine ((Set.finite_Icc (0 : ℤ) ((d : ℤ) * Fintype.card ι)).image
    (fun z : ℤ => (z : ℝ) / d)).subset ?_
  rintro _ ⟨t, rfl⟩
  obtain ⟨z, hz⟩ := (hx t).dimension hd hp
  refine ⟨z, ?_, ?_⟩
  · have hl := vnDim_nonneg (X t).1
    have hu := vnDim_mono (show (X t).1 ≤ ⊤ from le_top)
    rw [vnDim_top] at hu
    have hb : (0 : ℝ) ≤ z ∧ (z : ℝ) ≤ d * (Fintype.card ι : ℝ) := by
      rw [← hz]
      exact ⟨mul_nonneg hr.le hl, mul_le_mul_of_nonneg_left hu hr.le⟩
    rw [Set.mem_Icc]
    exact_mod_cast hb
  · exact (div_eq_iff hr.ne').mpr (hz.symm.trans (mul_comm _ _))

theorem right_average (W : InvariantSubspace ι G) :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n,
      dim (selection W (((k + 1 : ℕ) : ℝ) / n))) / n) atTop (𝓝 (dim W)) := by
  let f := fun t => dim (selection W t)
  have hz : Tendsto (fun n : ℕ => (f 0 - f 1) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht := (selection_average W).sub hz
  rw [sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  have he := Finset.sum_range_sub' (fun k : ℕ => f ((k : ℝ) / n)) n
  rw [Finset.sum_sub_distrib, Nat.cast_zero, zero_div, div_self hp.ne'] at he
  change (∑ k ∈ Finset.range n, f ((k : ℝ) / n)) / n - (f 0 - f 1) / n = _
  rw [← sub_div, ← he, sub_sub_cancel]

variable {I : Type*} [Fintype I] {J : I → Type*} [∀ i, Fintype (J i)]

theorem weighted_selection (hd : RankDenominator G d) (hp : 0 < d)
    (W : ∀ i, InvariantSubspace (J i) G) (c : I → ℝ) :
    ∃ t ∈ Set.Ioc (0 : ℝ) 1, (∑ i, c i * dim (selection (W i) t)) ≤ ∑ i, c i * dim (W i) := by
  let f (t : ℝ) := ∑ i, c i * dim (selection (W i) t)
  have hf (s : Finset I) : (Set.range fun t : ℝ =>
      ∑ i ∈ s, c i * dim (selection (W i) t)).Finite := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      have h := finite_dimensions hd hp (selection (W i)) (selection_mem _)
      refine ((h.prod ih).image fun p => c i * p.1 + p.2).subset ?_
      rintro _ ⟨t, rfl⟩
      exact ⟨(dim (selection (W i) t), ∑ j ∈ s, c j * dim (selection (W j) t)),
        ⟨⟨t, rfl⟩, ⟨t, rfl⟩⟩, rfl⟩
  have hF : (Set.range f).Finite := hf Finset.univ
  have hr := hF.subset (Set.image_subset_range f (Set.Ioc (0 : ℝ) 1))
  have hnr : hr.toFinset.Nonempty := ⟨f 1, hr.mem_toFinset.mpr
    ⟨1, ⟨zero_lt_one, le_rfl⟩, rfl⟩⟩
  obtain ⟨t, ht, he⟩ := hr.mem_toFinset.mp (hr.toFinset.min'_mem hnr)
  have hle (s) (hs : s ∈ Set.Ioc (0 : ℝ) 1) : f t ≤ f s := by
    rw [he]
    exact Finset.min'_le _ _ (hr.mem_toFinset.mpr ⟨s, hs, rfl⟩)
  refine ⟨t, ht, ge_of_tendsto
    (tendsto_finsetSum Finset.univ fun i _ => (right_average (W i)).const_mul (c i)) ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsum := Finset.sum_le_sum (s := Finset.range n) fun k hk =>
    hle (((k + 1 : ℕ) : ℝ) / n) ⟨by positivity, (div_le_one hn').mpr
      (by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hk))⟩
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  unfold f at hsum
  rw [Finset.sum_comm] at hsum
  simp only [← Finset.mul_sum] at hsum
  simp only [← mul_div_assoc, ← Finset.sum_div]
  exact (le_div_iff₀ hn').mpr ((mul_comm _ _).le.trans hsum)

end B0194.PPSubspace
