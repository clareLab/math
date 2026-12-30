module

public import B0194.Rank.OrbitMatrix
public import B0194.Rank.SimultaneousSelection
public import B0194.Rank.FiniteEdges

@[expose] public noncomputable section

namespace B0194.OrbitCoordinates

open Filter Topology InvariantSubspace
open scoped Classical

universe u

variable {G V V' : Type*} {ι ρ : Type u} [Group G] [MulAction G V] [MulAction G V']
  {label : ι → V} {row : ρ → V'} (C : OrbitCoordinates G label) (R : OrbitCoordinates G row)
  {d : ℕ}

def selectPP (W : C.Family) (t : ℝ) : C.Family := fun a => PPSubspace.selection (W a) t

def CommutesWithSelection : Prop :=
  ∀ a b u (hu : ∀ h : C.H a, u⁻¹ * (h : G) * u ∈ R.H b)
    (X : InvariantSubspace (C.J a) (C.H a)) (t : ℝ),
    PPSubspace.selection (induced (C.inclusion_injective a u hu) X) t =
      induced (C.inclusion_injective a u hu) (PPSubspace.selection X t)

theorem average_total (W : C.Family) :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, C.total (C.selectPP W ((k : ℝ) / n))) / n)
      atTop (𝓝 (C.total W)) := by
  have he (n : ℕ) : (∑ k ∈ Finset.range n, C.total (C.selectPP W ((k : ℝ) / n))) / n =
      ∑ a : C.A, (∑ k ∈ Finset.range n, dim (PPSubspace.selection (W a) ((k : ℝ) / n))) / n := by
    unfold total
    rw [Finset.sum_comm, Finset.sum_div]
    rfl
  simp only [he]
  exact tendsto_finsetSum _ fun a _ => PPSubspace.selection_average (W a)

theorem finite_total (W : C.Family) (hp : 0 < d) (hd : ∀ a, RankDenominator (C.H a) d) :
    (Set.range fun t => C.total (C.selectPP W t)).Finite := by
  suffices ∀ s : Finset C.A, (Set.range fun t =>
      ∑ a ∈ s, dim (PPSubspace.selection (W a) t)).Finite from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have h := PPSubspace.finite_dimensions (hd a) hp (PPSubspace.selection (W a))
      (PPSubspace.selection_mem _)
    refine ((h.prod ih).image fun p => p.1 + p.2).subset ?_
    rintro _ ⟨t, rfl⟩
    exact ⟨(dim (PPSubspace.selection (W a) t), ∑ b ∈ s, dim (PPSubspace.selection (W b) t)),
      ⟨⟨t, rfl⟩, ⟨t, rfl⟩⟩, rfl⟩

theorem total_denominator (W : C.Family) (hp : 0 < d)
    (hd : ∀ a, RankDenominator (C.H a) d) (t : ℝ) :
    ∃ z : ℤ, (d : ℝ) * C.total (C.selectPP W t) = z := by
  choose z hz using fun a => (PPSubspace.selection_mem (W a) t).dimension (hd a) hp
  refine ⟨∑ a, z a, ?_⟩
  rw [total, Finset.mul_sum, Int.cast_sum]
  exact Finset.sum_congr rfl fun a _ => hz a

variable [Fintype ι] [Fintype ρ] (M : Matrix ρ ι (MonoidAlgebra ℂ G))

theorem mapsTo_selectPP (hs : C.CommutesWithSelection R)
    {W : C.Family} {Y : R.Family} (h : C.MapsTo R (convolveCLM M) W Y) (t : ℝ) :
    C.MapsTo R (convolveCLM M) (C.selectPP W t) (R.selectPP Y t) := by
  intro a b u hu
  obtain ⟨A, he⟩ := C.exists_block_matrix R M a b u
  have hm := h a b u hu
  rw [he] at hm
  unfold selectPP
  rw [← hs a b u hu, he]
  exact PPSubspace.matrix_selection A (W := induced (C.inclusion_injective a u hu) (W a))
    (V := Y b) hm t

omit [Fintype ι] [Fintype ρ] in
theorem exists_selected_minimum (hp : 0 < d) (hc : ∀ a, RankDenominator (C.H a) d)
    (hr : ∀ b, RankDenominator (R.H b) d) (W : C.Family) (Y : R.Family) :
    ∃ t, R.total (R.selectPP Y t) - C.total (C.selectPP W t) ≤ R.total Y - C.total W := by
  let f (t : ℝ) := R.total (R.selectPP Y t) - C.total (C.selectPP W t)
  have hf : (Set.range f).Finite := by
    refine (((R.finite_total Y hp hr).prod (C.finite_total W hp hc)).image
      fun p => p.1 - p.2).subset ?_
    rintro _ ⟨t, rfl⟩
    exact ⟨(R.total (R.selectPP Y t), C.total (C.selectPP W t)), ⟨⟨t, rfl⟩, ⟨t, rfl⟩⟩, rfl⟩
  have hn : hf.toFinset.Nonempty := ⟨f 0, hf.mem_toFinset.mpr ⟨0, rfl⟩⟩
  obtain ⟨t, ht⟩ := hf.mem_toFinset.mp (hf.toFinset.min'_mem hn)
  have hl (s : ℝ) : f t ≤ f s := by
    rw [ht]
    exact Finset.min'_le _ _ (hf.mem_toFinset.mpr ⟨s, rfl⟩)
  refine ⟨t, ge_of_tendsto ((R.average_total Y).sub (C.average_total W)) ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn'
  have hn'' : (0 : ℝ) < n := by exact_mod_cast hn'
  have hsum := Finset.sum_le_sum (s := Finset.range n) fun k _ => hl ((k : ℝ) / n)
  unfold f at hsum
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_sub_distrib] at hsum
  simp only [← sub_div]
  exact (le_div_iff₀ hn'').mpr ((mul_comm _ _).le.trans hsum)

theorem rank_denominator (hp : 0 < d) (hc : ∀ a, RankDenominator (C.H a) d)
    (hr : ∀ b, RankDenominator (R.H b) d) (hs : C.CommutesWithSelection R)
    (hm : RespectsStabilizers label row (convolveCLM M))
    (ha : C.AttainsMinimum R (convolveCLM M)) : ∃ z : ℤ, (d : ℝ) * vnRank M = z := by
  obtain ⟨W, Y, h, he⟩ := ha
  obtain ⟨t, ht⟩ := C.exists_selected_minimum R hp hc hr W Y
  have hl := C.rank_le R _ (convolveCLM_commutes M) hm (C.mapsTo_selectPP R M hs h t)
  have he' : vnRank M =
      (Fintype.card ι : ℝ) - C.total (C.selectPP W t) + R.total (R.selectPP Y t) := by
    rw [vnRank_eq_vnDim, opRange_eq_range]
    linarith
  obtain ⟨x, hx⟩ := C.total_denominator W hp hc t
  obtain ⟨y, hy⟩ := R.total_denominator Y hp hr t
  refine ⟨(d : ℤ) * Fintype.card ι - x + y, ?_⟩
  rw [he', mul_add, mul_sub, hx, hy]
  push_cast
  rfl

end B0194.OrbitCoordinates
